//! Filesystem acquisition for the native and WASI command adapters.

use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{Diagnostic, codes, ensure_diag, internal};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

pub fn normalize(path: &Path) -> PathBuf {
    let mut result = PathBuf::new();
    for part in path.components() {
        match part {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir
                if result.file_name().is_some_and(|name| name != "..") =>
            {
                result.pop();
            }
            _ => result.push(part),
        }
    }
    result
}

/// Acquire the entry's local dependencies before running the in-memory module resolver.
pub fn load(source: &str, entry: &str) -> Result<BTreeMap<String, String>> {
    let mut sources = BTreeMap::<String, String>::new();
    let entry = normalize(Path::new(entry));
    let mut pending = vec![(entry.clone(), Vec::new())];
    let mut visited = BTreeSet::new();
    while let Some((identity, mut ancestors)) = pending.pop() {
        let canonical = identity.canonicalize().unwrap_or_else(|_| identity.clone());
        ensure_diag!(
            !ancestors.contains(&canonical),
            codes::CYCLIC_IMPORT,
            "cyclic module import: {}",
            identity.display()
        );
        if !visited.insert(identity.clone()) {
            continue;
        }
        ancestors.push(canonical);
        let text = if identity == entry {
            source
        } else {
            sources
                .get(identity.to_string_lossy().as_ref())
                .ok_or_else(|| internal!("Missing queued source: {}", identity.display()))?
        };
        let module = crate::source::parse(text, &identity.to_string_lossy())?;
        for import in super::modules::imports(&module) {
            let Some(path) = super::modules::candidates(&identity, &import)?
                .into_iter()
                .find(|path| path.is_file())
            else {
                continue;
            };
            if sources.contains_key(path.to_string_lossy().as_ref()) {
                continue;
            }
            let contents = fs::read_to_string(&path)
                .map_err(|err| Diagnostic::io(format!("Reading {}", path.display()), &err))?;
            sources.insert(path.to_string_lossy().into_owned(), contents);
            pending.push((path, ancestors.clone()));
        }
    }
    Ok(sources)
}
