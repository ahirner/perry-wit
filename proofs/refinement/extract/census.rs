//! How many functions of the conformance programs the validator proves.
use super::{
    data::{Operator, Scope},
    *,
};
use std::collections::{BTreeMap, BTreeSet};

/// The functions that compile correctly as far as the validator can tell. Raise it with coverage.
const VALIDATED: usize = 296;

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
        let mut c = compile(name, &text);
        let targets = c.targets();
        let report = validator.validate(&c.sources, &targets);
        assert_eq!(report.outcomes.len(), c.sources.functions.len());
        let functions = c
            .sources
            .functions
            .iter()
            .zip(report.outcomes)
            .map(|(h, outcome)| {
                let function = match c.names.get_index(h.symbol) {
                    Some(Name::Function(id)) => c.display.get(id).cloned(),
                    _ => None,
                }
                .unwrap_or_else(|| format!("function {}", h.symbol));
                let detail = match &outcome {
                    Judgment::Different(instance) => {
                        let target = targets.functions.iter().find(|m| m.instance == *instance);
                        format!("{h:?}\n{target:?}\n{:?}", c.names)
                    }
                    Judgment::Proven(_, operations) => {
                        let operations: BTreeSet<_> = operations
                            .iter()
                            .map(|&op| describe(op, &c.names, &c.display))
                            .collect();
                        format!("{operations:?}")
                    }
                    _ => String::new(),
                };
                (format!("{name} {function}"), outcome, detail)
            })
            .collect::<Vec<_>>();
        (functions, report.linked)
    });
    let linked = found
        .iter()
        .filter(|(functions, linked)| *linked && !functions.is_empty())
        .count();
    assert!(linked > 0, "no nonempty conformance module linked");
    println!("{linked} complete modules");
    let mut count = BTreeMap::new();
    let (mut wrong, mut validated) = (Vec::new(), 0);
    for (name, outcome, detail) in found.into_iter().flat_map(|(functions, _)| functions) {
        validated += usize::from(matches!(outcome, Judgment::Proven(..)));
        let kind = outcome.kind();
        *count.entry(kind).or_insert(0) += 1;
        match outcome {
            Judgment::Proven(..) => println!("{name}: {kind} {detail}"),
            Judgment::Different(_) => {
                println!("{name}: different\n{detail}");
                wrong.push(name);
            }
            Judgment::NotExported => wrong.push(name),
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

fn describe(operator: Operator, names: &Names, display: &HashMap<u32, String>) -> String {
    let name = |name: usize| match &names[name] {
        Name::Function(id) => display.get(id).map_or("closure", String::as_str).to_owned(),
        Name::Operator(operator) => (*operator).to_owned(),
        Name::Property(key) => format!(".{key}"),
        Name::Object(shape) => {
            let keys = shape.iter().map(|&key| &names[key]);
            let keys = keys.filter_map(|key| match key {
                Name::Property(key) => Some(key.as_str()),
                _ => None,
            });
            format!("{{{}}}", keys.collect::<Vec<_>>().join(", "))
        }
        name => format!("{name:?}"),
    };
    match operator {
        Operator::New(shape) => format!("new {}", name(shape)),
        Operator::Compare(relation) => format!("{relation:?}"),
        Operator::Cell(_) => "create a cell".into(),
        Operator::Ready | Operator::Read => "read a cell".into(),
        Operator::Write | Operator::Initialize => "write a cell".into(),
        Operator::Get(property) => format!("get {}", name(property)),
        Operator::Set(property) => format!("set {}", name(property)),
        Operator::Closure(code) => format!("closure {}", name(code)),
        Operator::Call(code) => format!("call {}", name(code)),
        Operator::Named(operator) => name(operator),
        operator => format!("{operator:?}"),
    }
}

impl Judgment {
    pub(super) fn kind(&self) -> &'static str {
        match self {
            Judgment::UnsupportedSource => "unsupported source",
            Judgment::NotCompiled => "not compiled",
            Judgment::NotExported => "not exported",
            Judgment::UnsupportedTarget => "unsupported target",
            Judgment::OutOfBudget => "out of budget",
            Judgment::Different(_) => "different",
            Judgment::Proven(scope, operations) => match (scope, operations.is_empty()) {
                (Scope::Every, true) => "proven",
                (Scope::Every, false) => "proven except for operations",
                (Scope::Typed, true) => "proven for typed inputs",
                (Scope::Typed, false) => "proven for typed inputs except for operations",
            },
        }
    }
}
