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
    let (mut wrong, mut validated) = (Vec::new(), 0);
    for (name, outcome) in found.into_iter().flatten() {
        validated += usize::from(outcome.validates());
        let kind = match &outcome {
            Outcome::UnsupportedSource => "unsupported source",
            Outcome::NotCompiled => "not compiled",
            Outcome::NotExported => "not exported",
            Outcome::UnsupportedTarget => "unsupported target",
            Outcome::OutOfBudget => "out of budget",
            Outcome::Different(_) => "different",
            Outcome::Proven(scope, operations) => match (scope, operations.is_empty()) {
                (Scope::Every, true) => "proven",
                (Scope::Every, false) => "proven except for operations",
                (Scope::Typed, true) => "proven for typed inputs",
                (Scope::Typed, false) => "proven for typed inputs except for operations",
            },
        };
        *count.entry(kind).or_insert(0) += 1;
        match outcome {
            Outcome::Proven(_, operations) => println!("{name}: {kind} {operations:?}"),
            Outcome::Different(detail) => {
                println!("{name}: different\n{detail}");
                wrong.push(name);
            }
            Outcome::NotExported => wrong.push(name),
            _ => {}
        }
    }
    println!("Functions of the conformance programs: {count:?}");
    assert!(wrong.is_empty(), "different or not exported: {wrong:?}");
    assert!(
        validated >= VALIDATED,
        "{validated} of {VALIDATED} functions"
    );
}
