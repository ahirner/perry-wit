//! The verdict on every specialization of a function.
use super::{
    data::{Block, Linkage, Operator, Scope},
    *,
};
use std::collections::BTreeSet;

#[derive(PartialEq, Eq, Debug)]
pub(super) enum Outcome {
    UnsupportedSource,
    NotCompiled,
    NotExported,
    UnsupportedTarget,
    OutOfBudget,
    Different(String),
    ProvenExcept(Scope, BTreeSet<String>),
    Proven(Scope),
}

impl Outcome {
    pub(super) fn validates(&self) -> bool {
        matches!(self, Self::Proven(_) | Self::ProvenExcept(..))
    }

    /// An unused function has no target that could be wrong.
    pub(super) fn fails(&self) -> bool {
        !self.validates() && *self != Self::NotCompiled
    }
}

impl Compilation {
    /// The functions and closures with their outcomes.
    pub(super) fn outcomes(&mut self, validator: &mut Validator) -> Vec<(String, Outcome)> {
        let display = (self.sources.iter())
            .map(|source| (source.id, source.display.clone()))
            .collect();
        let (lowered, interfaces) = (&self.lowered, &self.interfaces);
        let mut compiled: HashMap<u32, Vec<FuncOp>> = HashMap::new();
        for f in lowered.functions() {
            if let Some(declaration) = lowered.declaration(&f) {
                compiled.entry(declaration.id).or_default().push(f);
            }
        }
        (self.sources.iter_mut())
            .map(|source| {
                let export = self.exports.get(&source.id);
                let targets = compiled.remove(&source.id).unwrap_or_default();
                let targets = (targets.iter())
                    .map(|f| |names: &mut Names| mir::extract(lowered, interfaces, f, names));
                let outcome = judge(validator, source, export, targets, &display);
                (source.display.clone(), outcome)
            })
            .collect()
    }
}

/// The weakest outcome of all specializations of a function.
fn judge(
    validator: &mut Validator,
    source: &mut Source,
    export: Option<&String>,
    targets: impl ExactSizeIterator<Item = impl FnOnce(&mut Names) -> Mir>,
    display: &HashMap<u32, String>,
) -> Outcome {
    let (h, names) = (&mut source.hir, &mut source.names);
    if h.body == Block::Unsupported {
        return Outcome::UnsupportedSource;
    }
    if targets.len() == 0 {
        return Outcome::NotCompiled;
    }
    let (mut covered, mut assumed) = (Scope::Every, BTreeSet::new());
    for extract in targets {
        let m = extract(names);
        let symbol = match (m.linkage, export) {
            (Linkage::Export, Some(name)) => Name::Export(name.clone()),
            _ => Name::Function(source.id),
        };
        h.symbol = names.insert_full(symbol).0;
        let (scope, operators) = match validator.judge(h, &m) {
            Verdict::Unsupported => return Outcome::UnsupportedTarget,
            Verdict::OutOfBudget => return Outcome::OutOfBudget,
            Verdict::Different => return Outcome::Different(format!("{h:?}\n{m:?}\n{names:?}")),
            Verdict::Proven(scope) => (scope, Vec::new()),
            Verdict::ProvenExcept(scope, operators) => (scope, operators),
        };
        if scope == Scope::Typed {
            covered = Scope::Typed;
        }
        let describe = |operator| describe(operator, names, display);
        assumed.extend(operators.into_iter().map(describe));
    }
    if assumed.is_empty() {
        Outcome::Proven(covered)
    } else {
        Outcome::ProvenExcept(covered, assumed)
    }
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
        Operator::Get(property) => format!("get {}", name(property)),
        Operator::Set(property) => format!("set {}", name(property)),
        Operator::Closure(code) => format!("closure {}", name(code)),
        Operator::Call(code) => format!("call {}", name(code)),
        Operator::Named(operator) => name(operator),
        operator => format!("{operator:?}"),
    }
}
