//! How many functions of the conformance programs the validator proves.
use super::{data::Operator, *};
use pliron::builtin::op_interfaces::SymbolOpInterface;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The functions that compile correctly as far as the validator can tell. Raise it with coverage.
const VALIDATED: usize = 11;

#[derive(PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Outcome {
    UnsupportedSource,
    NotCompiled,
    UnsupportedTarget,
    Rejected(String),
    ProvenExcept(BTreeSet<String>),
    Proven,
}

fn unsupported(m: &Mir) -> bool {
    format!("{m:?}").contains("Unsupported")
}

/// The weakest outcome of all specializations of a function.
fn judge(
    validator: &mut Validator,
    h: &Hir,
    names: &mut IndexSet<String>,
    ctx: &Context,
    (name, specializations): (&str, &[FuncOp]),
) -> Outcome {
    if !validator.admits(h) {
        return Outcome::UnsupportedSource;
    }
    let mut assumed = BTreeSet::new();
    for function in specializations {
        let m = mir::extract(ctx, (name, function), names);
        match validator.judge(h, &m) {
            Verdict::Rejected if unsupported(&m) => return Outcome::UnsupportedTarget,
            Verdict::Rejected => return Outcome::Rejected(format!("{h:?}\n{m:?}\n{names:?}")),
            Verdict::Proven => {}
            Verdict::ProvenExcept(operators) => {
                assumed.extend(operators.into_iter().map(|operator| match operator {
                    Operator::Compare(relation) => format!("{relation:?}"),
                    Operator::Truthy => "Truthy".into(),
                    Operator::Named(name, _) => names[name].clone(),
                }));
            }
        }
    }
    match (specializations, assumed.is_empty()) {
        ([], _) => Outcome::NotCompiled,
        (_, true) => Outcome::Proven,
        (_, false) => Outcome::ProvenExcept(assumed),
    }
}

fn outcomes(validator: &mut Validator, path: &str, text: &str) -> Vec<(String, Outcome)> {
    let sources = Default::default();
    let types = Default::default();
    let program = perry_input::prepare(text, path, &sources, &types, None).unwrap();
    let functions = &program.source.bodies.functions;
    let captured: Vec<_> = (functions.iter())
        .filter(|f| !program.source.locations.is_embedded(f.byte_offset))
        .map(|f| {
            let mut names = IndexSet::new();
            let h = hir::identifies(functions, &f.name)
                .then(|| hir::extract(&program, (&f.name, f), &mut names));
            (f.name.clone(), h, names)
        })
        .collect();
    let (ctx, module) = lower(program, &types);
    let mut compiled: HashMap<String, Vec<FuncOp>> = HashMap::new();
    for f in pliron_control::functions(module, &ctx) {
        let symbol = f.get_symbol_name(&ctx).to_string();
        let name = hir::source_name(&symbol).to_owned();
        compiled.entry(name).or_default().push(f);
    }
    captured
        .into_iter()
        .map(|(name, h, mut names)| {
            let specializations = compiled.get(&name).map_or(&[][..], Vec::as_slice);
            let outcome = h.map_or(Outcome::UnsupportedSource, |h| {
                judge(validator, &h, &mut names, &ctx, (&name, specializations))
            });
            (format!("{path} {name}"), outcome)
        })
        .collect()
}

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
        outcomes(validator, name, &std::fs::read_to_string(path).unwrap())
    });
    let mut count = BTreeMap::new();
    let mut rejections = Vec::new();
    for (name, outcome) in found.into_iter().flatten() {
        let kind = match &outcome {
            Outcome::UnsupportedSource => "unsupported source",
            Outcome::NotCompiled => "not compiled",
            Outcome::UnsupportedTarget => "unsupported target",
            Outcome::Rejected(_) => "rejected",
            Outcome::ProvenExcept(_) => "proven except for operations",
            Outcome::Proven => "proven",
        };
        *count.entry(kind).or_insert(0) += 1;
        match outcome {
            Outcome::Proven => println!("{name}: proven"),
            Outcome::ProvenExcept(assumed) => println!("{name}: proven except for {assumed:?}"),
            Outcome::Rejected(detail) => rejections.push(format!("{name}\n{detail}")),
            _ => {}
        }
    }
    println!("Functions of the conformance programs: {count:?}");
    assert!(rejections.is_empty(), "rejected {}", rejections.join("\n"));
    let validated =
        count.get("proven").unwrap_or(&0) + count.get("proven except for operations").unwrap_or(&0);
    assert!(
        validated >= VALIDATED,
        "{validated} of {VALIDATED} functions"
    );
}
