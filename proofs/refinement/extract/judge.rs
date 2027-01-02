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
    /// The target lacks an entry that the host can call.
    NotExported,
    UnsupportedTarget,
    OutOfBudget,
    Different(String),
    /// The proof assumes that each of the operations means the same in source and target.
    Proven(Scope, BTreeSet<String>),
}

impl Outcome {
    pub(super) fn validates(&self) -> bool {
        matches!(self, Self::Proven(..))
    }

    /// An unused function has no target that could be wrong.
    pub(super) fn fails(&self) -> bool {
        !self.validates() && *self != Self::NotCompiled
    }

    /// The outcome of two specializations. Nothing hides a difference.
    fn and(self, other: Self) -> Self {
        match (self, other) {
            (different @ Self::Different(_), _) | (_, different @ Self::Different(_)) => different,
            (Self::Proven(a, mut operations), Self::Proven(b, more)) => {
                operations.extend(more);
                Self::Proven(if a == b { a } else { Scope::Typed }, operations)
            }
            (Self::Proven(..), undecided) | (undecided, _) => undecided,
        }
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
                let exports = self.exports.get(&source.id).map_or(&[][..], Vec::as_slice);
                let targets = compiled.remove(&source.id).unwrap_or_default();
                let exported: Vec<_> = (targets.iter())
                    .flat_map(|f| perry_mir::export_names(&lowered.ctx, f))
                    .collect();
                let callable = |name: &String| exported.iter().any(|entry| entry.as_str() == name);
                let outcome = if exports.iter().all(callable) {
                    let targets = (targets.iter())
                        .map(|f| |names: &mut Names| mir::extract(lowered, interfaces, f, names));
                    judge(validator, source, exports, targets, &display)
                } else {
                    Outcome::NotExported
                };
                (source.display.clone(), outcome)
            })
            .collect()
    }
}

/// The outcome of all specializations of a function.
fn judge(
    validator: &mut Validator,
    source: &mut Source,
    exports: &[String],
    targets: impl Iterator<Item = impl FnOnce(&mut Names) -> Mir>,
    display: &HashMap<u32, String>,
) -> Outcome {
    let (h, names) = (&mut source.hir, &mut source.names);
    if h.body == Block::Unsupported {
        return Outcome::UnsupportedSource;
    }
    let outcomes = targets.map(|extract| {
        let m = extract(names);
        let symbol = match (m.linkage, exports) {
            (Linkage::Export, [name]) => Name::Export(name.clone()),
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
        let describe = |operator| describe(operator, names, display);
        Outcome::Proven(scope, operators.into_iter().map(describe).collect())
    });
    outcomes
        .reduce(Outcome::and)
        .unwrap_or(Outcome::NotCompiled)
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
