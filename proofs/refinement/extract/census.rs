//! How many functions of the conformance programs the validator proves.
use super::{data::Operator, *};
use pliron::builtin::op_interfaces::SymbolOpInterface;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The functions that compile correctly as far as the validator can tell. Raise it with coverage.
const VALIDATED: usize = 23;

/// A specialization decides these by a type that the source leaves open. A record is always true.
const REJECTED: [&str; 1] = ["specialized_calls.ts present"];

#[derive(PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Outcome {
    UnsupportedSource,
    NotCompiled,
    UnsupportedTarget,
    Rejected(String),
    ProvenExcept(BTreeSet<String>),
    Proven,
}

fn defined(op: &MirOp) -> &[Def] {
    match op {
        MirOp::Block(_, arguments) => arguments,
        MirOp::Constant(result, _)
        | MirOp::Alloc(result, ..)
        | MirOp::Open(result)
        | MirOp::View(result, _)
        | MirOp::FieldGet(result, ..)
        | MirOp::Operate(result, ..) => std::slice::from_ref(result),
        MirOp::CondBr(..) | MirOp::Br(..) | MirOp::Return(_) | MirOp::Unsupported => &[],
    }
}

fn unsupported(m: &Mir) -> bool {
    let definitions = m.args.iter().chain(m.body.iter().flat_map(defined));
    let mut sorts = (m.inputs.iter().chain([&m.output]))
        .chain(m.layouts.iter().flatten().map(|slot| &slot.ty))
        .chain(definitions.map(|definition| &definition.ty));
    m.body.contains(&MirOp::Unsupported) || sorts.any(|sort| *sort == Sort::Unsupported)
}

impl Outcome {
    pub(super) fn validates(&self) -> bool {
        matches!(self, Self::Proven | Self::ProvenExcept(_))
    }
}

struct Target<'a> {
    lowered: &'a Lowered,
    callees: &'a hir::Callees,
    display: &'a HashMap<u32, String>,
}

/// The weakest outcome of all specializations of a function.
fn judge(
    validator: &mut Validator,
    target: &Target<'_>,
    h: &Hir,
    (id, specializations): (u32, &[FuncOp]),
    names: &mut Names,
) -> Outcome {
    if !validator.admits(h) {
        return Outcome::UnsupportedSource;
    }
    let mut assumed = BTreeSet::new();
    for function in specializations {
        let function = (Name::Function(id), function);
        let m = mir::extract(target.lowered, target.callees, function, names);
        match validator.judge(h, &m) {
            Verdict::Rejected if unsupported(&m) => return Outcome::UnsupportedTarget,
            Verdict::Rejected => return Outcome::Rejected(format!("{h:?}\n{m:?}\n{names:?}")),
            Verdict::Proven => {}
            Verdict::ProvenExcept(operators) => {
                assumed.extend(operators.into_iter().map(|operator| match operator {
                    Operator::Compare(relation) => format!("{relation:?}"),
                    Operator::Truthy => "Truthy".into(),
                    Operator::Named(name, _) => match &names[name] {
                        Name::Function(id) => format!("call {}", target.display[id]),
                        Name::Operator(operator) => (*operator).into(),
                        name => panic!("{name:?} is no operation"),
                    },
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

pub(super) fn outcomes(
    validator: &mut Validator,
    path: &str,
    text: &str,
) -> Vec<(String, Outcome)> {
    let sources = Default::default();
    let types = Default::default();
    let program = perry_input::prepare(text, path, &sources, &types, None).unwrap();
    let functions = &program.source.bodies.functions;
    let callees = hir::callees(functions);
    let display = functions.iter().map(|f| (f.id, f.name.clone())).collect();
    let captured: Vec<_> = (functions.iter())
        .filter(|f| !program.source.locations.is_embedded(f.byte_offset))
        .map(|f| {
            let mut names = Names::new();
            let h = hir::extract(&program, &callees, (Name::Function(f.id), f), &mut names);
            (f.id, h, names)
        })
        .collect();
    let lowered = lower(program, &types);
    let mut compiled: HashMap<u32, Vec<FuncOp>> = HashMap::new();
    for f in pliron_control::functions(lowered.module.get_operation(), &lowered.ctx) {
        if let Some(declaration) = (lowered.declarations).get(&f.get_symbol_name(&lowered.ctx)) {
            compiled.entry(declaration.id).or_default().push(f);
        }
    }
    let target = Target {
        lowered: &lowered,
        callees: &callees,
        display: &display,
    };
    captured
        .into_iter()
        .map(|(id, h, mut names)| {
            let specializations = compiled.get(&id).map_or(&[][..], Vec::as_slice);
            let outcome = judge(validator, &target, &h, (id, specializations), &mut names);
            (display[&id].clone(), outcome)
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
        let text = std::fs::read_to_string(path).unwrap();
        (outcomes(validator, name, &text).into_iter())
            .map(|(function, outcome)| (format!("{name} {function}"), outcome))
            .collect::<Vec<_>>()
    });
    let mut count = BTreeMap::new();
    let (mut rejected, mut validated) = (Vec::new(), 0);
    for (name, outcome) in found.into_iter().flatten() {
        validated += usize::from(outcome.validates());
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
            Outcome::Rejected(detail) => {
                println!("{name}: rejected\n{detail}");
                rejected.push(name);
            }
            _ => {}
        }
    }
    println!("Functions of the conformance programs: {count:?}");
    assert_eq!(rejected, REJECTED);
    assert!(
        validated >= VALIDATED,
        "{validated} of {VALIDATED} functions"
    );
}
