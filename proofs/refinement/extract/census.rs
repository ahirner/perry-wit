//! How many functions of the conformance programs the validator proves.
use super::{data::Scope, *};
use std::collections::BTreeMap;

/// The functions that compile correctly as far as the validator can tell. Raise it with coverage.
const VALIDATED: usize = 295;

#[test]
#[ignore = "scripts/check.sh witnesses supplies the verified executable"]
fn conformance_programs() {
    let cases = concat!(env!("CARGO_MANIFEST_DIR"), "/../conformance/cases");
    let paths: Vec<_> = (std::fs::read_dir(cases).unwrap())
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "ts"))
        .collect();
    let found = distribute(paths, |validator, path| {
        let name = path.file_name().unwrap().to_str().unwrap();
        let text = std::fs::read_to_string(path).unwrap();
        (compile(name, &text).outcomes(validator).into_iter())
            .map(|(function, outcome)| (format!("{name} {function}"), outcome))
            .collect::<Vec<_>>()
    });
    let mut count = BTreeMap::new();
    let (mut different, mut validated) = (Vec::new(), 0);
    for (name, outcome) in found.into_iter().flatten() {
        validated += usize::from(outcome.validates());
        let kind = match &outcome {
            Outcome::UnsupportedSource => "unsupported source",
            Outcome::NotCompiled => "not compiled",
            Outcome::NotExported => "not exported",
            Outcome::UnsupportedTarget => "unsupported target",
            Outcome::OutOfBudget => "out of budget",
            Outcome::Different(_) => "different",
            Outcome::ProvenExcept(Scope::Every, _) => "proven except for operations",
            Outcome::ProvenExcept(Scope::Typed, _) => {
                "proven for typed inputs except for operations"
            }
            Outcome::Proven(Scope::Every) => "proven",
            Outcome::Proven(Scope::Typed) => "proven for typed inputs",
        };
        *count.entry(kind).or_insert(0) += 1;
        match outcome {
            Outcome::Proven(_) => println!("{name}: {kind}"),
            Outcome::ProvenExcept(_, assumed) => println!("{name}: {kind} {assumed:?}"),
            Outcome::Different(detail) => {
                println!("{name}: different\n{detail}");
                different.push(name);
            }
            _ => {}
        }
    }
    println!("Functions of the conformance programs: {count:?}");
    assert!(different.is_empty(), "different {different:?}");
    assert!(
        validated >= VALIDATED,
        "{validated} of {VALIDATED} functions"
    );
}
