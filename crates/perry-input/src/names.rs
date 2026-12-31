//! Names for bindings that rewrites declare in source scopes.
use std::collections::HashSet;

/// Prefix of every generated binding name.
const PREFIX: &str = "__perry_";

pub(crate) const MODULE_PREFIX: &str = "__perry_module_";

pub(crate) fn module_binding_name(index: usize, name: &str) -> String {
    format!("{MODULE_PREFIX}{index}_{name}")
}

pub(crate) fn is_reserved_binding(name: &str) -> bool {
    name.starts_with(PREFIX)
}

/// Allocates name prefixes that no source identifier starts with. Perry HIR resolves locals
/// by name, so a generated binding must not shadow or be shadowed by a source binding in any
/// scope.
#[derive(Default)]
pub(crate) struct FreshNames {
    /// Source identifiers that start with [PREFIX].
    taken: HashSet<String>,
    next: usize,
}

impl FreshNames {
    pub(crate) fn reserve(&mut self, name: &str) {
        if is_reserved_binding(name) {
            self.taken.insert(name.to_owned());
        }
    }

    /// A prefix `__perry_<purpose>_<n>_` that no source identifier starts with and that no
    /// earlier call returned. It is itself an identifier, and so is any extension of it.
    pub(crate) fn prefix(&mut self, purpose: &str) -> String {
        loop {
            self.next += 1;
            let prefix = format!("{PREFIX}{purpose}_{}_", self.next);
            if !self.taken.iter().any(|name| name.starts_with(&prefix)) {
                return prefix;
            }
        }
    }
}

pub fn has_source_offset(offset: u32) -> bool {
    offset != 0
}

pub fn function_label(name: &str) -> &str {
    let name = display_name(name);
    if name.is_empty() || name.starts_with("callback_") {
        "anonymous function"
    } else {
        name
    }
}

/// Strip only the internal module-mangling prefix (`__perry_module_<N>_`).
pub fn strip_module_prefix(name: &str) -> &str {
    name.strip_prefix(MODULE_PREFIX)
        .and_then(|rest| {
            let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
            (digits > 0)
                .then(|| rest.get(digits..)?.strip_prefix('_'))
                .flatten()
        })
        .unwrap_or(name)
}

/// Strip internal module-mangling prefixes (`__perry_module_<N>_`) and object-literal method
/// wrappers (`__obj_method_<name>_<N>`) for user-facing diagnostic names.
pub fn display_name(name: &str) -> &str {
    let name = strip_module_prefix(name);
    name.strip_prefix("__obj_method_")
        .and_then(|rest| {
            let (base, suffix) = rest.rsplit_once('_')?;
            (!base.is_empty() && !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()))
                .then_some(base)
        })
        .unwrap_or(name)
}

/// The source name of a binding in the flattened runtime module.
pub fn runtime_member(name: &str) -> Option<&str> {
    name.strip_prefix(MODULE_PREFIX)?.strip_prefix("0_")
}

use perry_parser::swc_ecma_ast as ast;
/// The property a static member read names: `object.name` or `object["name"]`.
pub(crate) fn static_name(prop: &ast::MemberProp) -> Option<&str> {
    match prop {
        ast::MemberProp::Ident(name) => Some(name.sym.as_ref()),
        ast::MemberProp::Computed(computed) => match computed.expr.as_ref() {
            ast::Expr::Lit(ast::Lit::Str(text)) => text.value.as_str(),
            _ => None,
        },
        ast::MemberProp::PrivateName(_) => None,
    }
}

use std::path::{Path, PathBuf};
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
