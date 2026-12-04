//! Facts a branch condition proves about the values read in each arm, recovered from source
//! guards because Perry HIR carries no flow-sensitive types.
use crate::Absence;
use perry_hir::{
    ir::{CompareOp, Expr, LogicalOp, SwitchCase, UnaryOp},
    types::LocalId,
};

/// Access path rooted at a local through property reads, such as `x` or `x.a.b`.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(crate) struct Path<'s>(LocalId, Vec<&'s str>);

impl<'s> Path<'s> {
    /// The path of the local itself.
    pub(crate) fn local(id: LocalId) -> Self {
        Self(id, Vec::new())
    }

    /// The local the path starts at.
    pub(crate) fn root(&self) -> LocalId {
        self.0
    }
}

/// The access path `expr` reads, or `None` when it is not a local or a property chain on one.
pub(crate) fn path(expr: &Expr) -> Option<Path<'_>> {
    match expr {
        Expr::LocalGet(id) => Some(Path(*id, vec![])),
        Expr::PropertyGet {
            object, property, ..
        } => {
            let mut path = path(object)?;
            path.1.push(property.as_str());
            Some(path)
        }
        _ => None,
    }
}

/// A strict comparison of an access path with `undefined`: the path is defined in the arm
/// where the condition evaluates to `defined_when`.
#[derive(Debug)]
pub(crate) struct DefinedGuard<'s> {
    path: Path<'s>,
    defined_when: bool,
}

impl<'s> DefinedGuard<'s> {
    /// The guard `condition` establishes, if it is `p === undefined` or `p !== undefined`
    /// (either operand order) for an access path `p`.
    pub(crate) fn of(condition: &'s Expr) -> Option<Self> {
        let Expr::Compare {
            op, left, right, ..
        } = condition
        else {
            return None;
        };
        let (tested, Absence::Undefined, defined_when) = absence_test(*op, left, right)? else {
            return None;
        };
        Some(Self {
            path: path(tested)?,
            defined_when,
        })
    }

    /// Whether `expr`, evaluated in the arm where the condition is `truth`, reads the guarded
    /// path and is therefore not `undefined`.
    pub(crate) fn proves(&self, truth: bool, expr: &Expr) -> bool {
        self.defined_when == truth && path(expr).is_some_and(|path| path == self.path)
    }
}

/// What a narrowing guard compares with a string literal.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Discriminant {
    TypeOf,
    Tag,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Assignment {
    LiteralTag,
    TypeOf(&'static str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact<'s> {
    Tag(Discriminant, &'s str, bool),
    Excludes(Absence),
}

struct Guard<'s> {
    path: Path<'s>,
    fact: Fact<'s>,
    killed: bool,
}

pub(crate) fn always_present(rhs: &Expr) -> bool {
    matches!(
        rhs,
        Expr::New { .. }
            | Expr::Object(_)
            | Expr::Array(..)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Number(_)
            | Expr::Integer(_)
            | Expr::FuncRef(_)
            | Expr::Closure { .. }
    )
}

pub(crate) fn writes_property(expr: &Expr) -> bool {
    crate::hir_compat::member_assignment(expr).is_some()
        || matches!(
            expr,
            Expr::PropertyUpdate { .. }
                | Expr::Delete(_)
                | Expr::ObjectAssign { .. }
                | Expr::ObjectDefineProperty(..)
                | Expr::ObjectDefineProperties(..)
        )
}

impl Guard<'_> {
    fn reads_property(&self) -> bool {
        !self.path.1.is_empty() || matches!(self.fact, Fact::Tag(Discriminant::Tag, ..))
    }
}

fn absence_test<'a>(
    op: CompareOp,
    left: &'a Expr,
    right: &'a Expr,
) -> Option<(&'a Expr, Absence, bool)> {
    let (value, state) = match (left, right) {
        (value, Expr::Null) | (Expr::Null, value) => (value, Absence::Null),
        (value, Expr::Undefined) | (Expr::Undefined, value) => (value, Absence::Undefined),
        _ => return None,
    };
    Some(match op {
        CompareOp::Eq => (value, state, false),
        CompareOp::Ne => (value, state, true),
        CompareOp::LooseEq => (value, Absence::Both, false),
        CompareOp::LooseNe => (value, Absence::Both, true),
        _ => return None,
    })
}

fn comparisons<'s>(
    condition: &'s Expr,
    truth: bool,
    visit: &mut impl FnMut(CompareOp, &'s Expr, &'s Expr, bool),
) {
    match condition {
        Expr::Sequence(parts) => {
            if let Some(last) = parts.last() {
                comparisons(last, truth, visit);
            }
        }
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => comparisons(operand, !truth, visit),
        Expr::Logical {
            op, left, right, ..
        } if matches!((op, truth), (LogicalOp::And, true) | (LogicalOp::Or, false)) => {
            comparisons(left, truth, visit);
            comparisons(right, truth, visit);
        }
        Expr::Compare {
            op, left, right, ..
        } => visit(*op, left, right, truth),
        _ => {}
    }
}

fn truthy_locals(condition: &Expr, truth: bool, visit: &mut impl FnMut(LocalId)) {
    match condition {
        Expr::Sequence(parts) => {
            if let Some(last) = parts.last() {
                truthy_locals(last, truth, visit);
            }
        }
        Expr::LocalGet(local) if truth => visit(*local),
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => truthy_locals(operand, !truth, visit),
        Expr::Logical {
            op, left, right, ..
        } if matches!((op, truth), (LogicalOp::And, true) | (LogicalOp::Or, false)) => {
            truthy_locals(left, truth, visit);
            truthy_locals(right, truth, visit);
        }
        _ => {}
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Branch {
    depth: usize,
    kills: usize,
}

pub(crate) struct Arm<'s> {
    facts: Vec<Guard<'s>>,
    kills: Vec<usize>,
}

/// The guards in effect, appended as conditions narrow and truncated when branches exit.
/// An assignment kills the guards on its local in place, so lengths stay valid scope marks.
#[derive(Default)]
pub(crate) struct Guards<'s> {
    stack: Vec<Guard<'s>>,
    /// Stack indices in kill order, so a branch arm can undo the kills it made.
    kills: Vec<usize>,
}

impl<'s> Guards<'s> {
    /// The scope mark that [`Self::truncate`] returns to.
    pub(crate) fn depth(&self) -> usize {
        self.stack.len()
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        self.stack.truncate(len);
        self.kills.retain(|&index| index < len);
    }

    fn push(&mut self, path: Path<'s>, fact: Fact<'s>) {
        self.stack.push(Guard {
            path,
            fact,
            killed: false,
        });
    }

    fn facts<'a>(&'a self, path: &'a Path<'s>) -> impl Iterator<Item = Fact<'s>> + Clone + 'a {
        self.stack
            .iter()
            .filter(move |g| !g.killed && &g.path == path)
            .map(|g| g.fact)
    }

    pub(crate) fn tags<'a>(
        &'a self,
        path: &'a Path<'s>,
        discriminant: Discriminant,
    ) -> impl Iterator<Item = (&'s str, bool)> + Clone + 'a {
        self.facts(path).filter_map(move |fact| match fact {
            Fact::Tag(d, tag, equal) if d == discriminant => Some((tag, equal)),
            _ => None,
        })
    }

    pub(crate) fn excluded(&self, id: LocalId) -> Option<Absence> {
        self.facts(&Path::local(id))
            .filter_map(|fact| match fact {
                Fact::Excludes(state) => Some(state),
                _ => None,
            })
            .reduce(Absence::join)
    }

    /// Record the comparisons and truthiness facts that hold on this edge.
    pub(crate) fn condition(&mut self, condition: &'s Expr, truth: bool) {
        comparisons(condition, truth, &mut |op, left, right, truth| {
            match op {
                CompareOp::Eq => self.equality(left, right, truth),
                CompareOp::Ne => self.equality(left, right, !truth),
                _ => {}
            }
            if let Some((Expr::LocalGet(local), absence, excluded_when)) =
                absence_test(op, left, right)
                && truth == excluded_when
            {
                self.push(Path::local(*local), Fact::Excludes(absence));
            }
        });
        truthy_locals(condition, truth, &mut |local| {
            self.push(Path::local(local), Fact::Excludes(Absence::Both));
        });
    }

    /// A case comparison can narrow the original read only while the tests leave it intact.
    pub(crate) fn switch_discriminant(
        discriminant: &'s Expr,
        cases: &[SwitchCase],
    ) -> Option<&'s Expr> {
        cases
            .iter()
            .filter_map(|case| case.test.as_ref())
            .all(|test| {
                matches!(
                    test,
                    Expr::String(_)
                        | Expr::Bool(_)
                        | Expr::Number(_)
                        | Expr::Integer(_)
                        | Expr::Null
                        | Expr::Undefined
                )
            })
            .then_some(discriminant)
    }

    pub(crate) fn switch_case(
        &mut self,
        discriminant: Option<&'s Expr>,
        case: &'s SwitchCase,
        cases: &'s [SwitchCase],
        fallthrough: bool,
    ) {
        if let Some(discriminant) = discriminant.filter(|_| !fallthrough) {
            if let Some(test) = &case.test {
                self.equality(discriminant, test, true);
            } else {
                for test in cases.iter().filter_map(|case| case.test.as_ref()) {
                    self.equality(discriminant, test, false);
                }
            }
        }
    }

    /// Record that `left === right` is `equal` when one side is a tag or `typeof` of a path
    /// and the other a string.
    fn equality(&mut self, left: &'s Expr, right: &'s Expr, equal: bool) {
        let (object, tag, discriminant) = match (left, right) {
            (
                Expr::PropertyGet {
                    object, property, ..
                },
                Expr::String(tag),
            )
            | (
                Expr::String(tag),
                Expr::PropertyGet {
                    object, property, ..
                },
            ) if property == "tag" => (object, tag, Discriminant::Tag),
            (Expr::TypeOf(object), Expr::String(tag))
            | (Expr::String(tag), Expr::TypeOf(object)) => (object, tag, Discriminant::TypeOf),
            _ => return,
        };
        if let Some(path) = path(object) {
            self.push(path, Fact::Tag(discriminant, tag.as_str(), equal));
        }
    }

    /// End the guards on `local`, which is assigned or bound again.
    pub(crate) fn assign(&mut self, local: LocalId) {
        self.invalidate(|guard| guard.path.root() == local);
    }

    pub(crate) fn write_property(&mut self) {
        self.invalidate(|guard| guard.reads_property());
    }

    pub(crate) fn reenter(&mut self, locals: &crate::hir_compat::Locals) {
        use crate::engine::types::LocalFlags;
        self.invalidate(|guard| {
            guard.reads_property()
                || locals.index(guard.path.root()).is_some_and(|i| {
                    let flags = locals.rows[i].flags;
                    flags.contains(LocalFlags::MODULE)
                        || flags.contains(LocalFlags::CAPTURED)
                        || flags.contains(LocalFlags::GLOBAL_SLOT)
                })
        });
    }

    fn invalidate(&mut self, mut writes: impl FnMut(&Guard) -> bool) {
        for (index, guard) in self.stack.iter_mut().enumerate() {
            if !guard.killed && writes(guard) {
                guard.killed = true;
                self.kills.push(index);
            }
        }
    }

    /// After an assignment, `local` holds the alternative whose `discriminant` is `tag`.
    pub(crate) fn assigned(
        &mut self,
        local: LocalId,
        assignment: Option<Assignment>,
        literal: impl FnOnce() -> Option<&'s str>,
    ) {
        self.assign(local);
        let fact = match assignment {
            Some(Assignment::TypeOf(tag)) => Fact::Tag(Discriminant::TypeOf, tag, true),
            Some(Assignment::LiteralTag) => {
                let Some(tag) = literal() else { return };
                Fact::Tag(Discriminant::Tag, tag, true)
            }
            None => return,
        };
        self.push(Path::local(local), Fact::Excludes(Absence::Both));
        self.push(Path::local(local), fact);
    }

    pub(crate) fn branch(&self) -> Branch {
        Branch {
            depth: self.depth(),
            kills: self.kills.len(),
        }
    }

    pub(crate) fn other_arm(&mut self, branch: Branch) -> Arm<'s> {
        let facts = self
            .stack
            .drain(branch.depth..)
            .filter(|g| !g.killed)
            .collect();
        self.kills.retain(|&index| index < branch.depth);
        Arm {
            facts,
            kills: self.revive(branch.kills),
        }
    }

    /// Keep a fact at the join only when every incoming edge establishes it.
    pub(crate) fn join(
        &mut self,
        branch: Branch,
        then: Arm<'s>,
        then_reaches: bool,
        else_reaches: bool,
    ) {
        let otherwise = self.other_arm(branch);
        for arm in [
            then_reaches.then_some(&then),
            else_reaches.then_some(&otherwise),
        ]
        .into_iter()
        .flatten()
        {
            for &index in &arm.kills {
                if !self.stack[index].killed {
                    self.stack[index].killed = true;
                    self.kills.push(index);
                }
            }
        }
        match (then_reaches, else_reaches) {
            (true, false) => self.stack.extend(then.facts),
            (false, true) => self.stack.extend(otherwise.facts),
            (true, true) => {
                for left in then.facts {
                    for right in &otherwise.facts {
                        if left.path != right.path {
                            continue;
                        }
                        let fact = match (left.fact, right.fact) {
                            (a, b) if a == b => a,
                            (Fact::Excludes(Absence::Both), b @ Fact::Excludes(_)) => b,
                            (a @ Fact::Excludes(_), Fact::Excludes(Absence::Both)) => a,
                            _ => continue,
                        };
                        self.push(left.path.clone(), fact);
                        break;
                    }
                }
            }
            (false, false) => {}
        }
    }

    fn revive(&mut self, mark: usize) -> Vec<usize> {
        let revived = self.kills.split_off(mark);
        for &index in &revived {
            if let Some(guard) = self.stack.get_mut(index) {
                guard.killed = false;
            }
        }
        revived
    }
}
