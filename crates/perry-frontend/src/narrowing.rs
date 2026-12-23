//! Facts a branch condition proves about the values read in each arm, recovered from source
//! guards because Perry HIR carries no flow-sensitive types.
mod bounds;
mod execution;
use crate::{
    Absence,
    engine::types::{ExprIdx, comparison},
};
pub(crate) use bounds::IndexBound;
pub(crate) use execution::{Delivery, Execution};
use perry_hir::{
    ir::{ClassField, CompareOp, Expr, LogicalOp, SwitchCase, UnaryOp},
    types::LocalId,
};
use perry_mir::join::Monotone;

/// Access path rooted at a local through property reads, such as `x` or `x.a.b`.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(crate) struct Path<'s>(LocalId, Vec<&'s str>);

impl<'s> Path<'s> {
    /// The path of the local itself.
    pub(crate) fn local(id: LocalId) -> Self {
        Self(id, Vec::new())
    }

    /// The local the path starts at.
    fn root(&self) -> LocalId {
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Presence {
    Own,
    InChain,
}

pub(crate) fn tests_undefined(condition: &Expr, id: LocalId) -> bool {
    matches!(condition, Expr::Compare { op, left, right, .. }
        if matches!(absence_test(*op, left, right),
            Some((Expr::LocalGet(tested), Absence::Undefined, false)) if *tested == id))
}

/// The class or tag a narrowing guard tests.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Discriminant<'s> {
    TypeOf,
    InstanceOf,
    Property(&'s str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact<'s> {
    Index(IndexBound),
    Limited(Limit<'s>),
    Tag(Discriminant<'s>, &'s str, bool),
    Array(bool),
    Present(LocalId, Presence),
    Assigned,
    Stored(&'s str, ExprIdx),
    NotNull,
    Defined,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Below,
    Above,
}

#[derive(Clone, Copy)]
pub(crate) struct Limit<'s> {
    pub(crate) side: Side,
    pub(crate) strict: bool,
    pub(crate) value: &'s Expr,
}

impl PartialEq for Limit<'_> {
    fn eq(&self, other: &Self) -> bool {
        (self.side, self.strict) == (other.side, other.strict)
            && std::ptr::eq(self.value, other.value)
    }
}

impl Eq for Limit<'_> {}

/// The `tag` of a variant literal: an object literal or a constructor call whose literal fields
/// give `tag` a string. `fields` names the constructor's literal fields.
fn literal_tag<'s>(
    value: &'s Expr,
    fields: impl FnOnce() -> Option<&'s [ClassField]>,
) -> Option<&'s str> {
    let tag = match value {
        Expr::New { args, .. } => args.get(fields()?.iter().position(|f| f.name == "tag")?)?,
        Expr::Object(fields) => &fields.iter().find(|(name, _)| name == "tag")?.1,
        _ => return None,
    };
    match tag {
        Expr::String(tag) => Some(tag),
        _ => None,
    }
}

#[derive(PartialEq, Eq)]
struct Guard<'s> {
    path: Path<'s>,
    fact: Fact<'s>,
}

fn absence_test<'a>(
    op: CompareOp,
    left: &'a Expr,
    right: &'a Expr,
) -> Option<(&'a Expr, Absence, bool)> {
    use perry_mir::{Absent, CompareKind};
    let (value, state) = match (left, right) {
        (value, Expr::Null) | (Expr::Null, value) => (value, Absent::Null),
        (value, Expr::Undefined) | (Expr::Undefined, value) => (value, Absent::Undefined),
        _ => return None,
    };
    let (kind, loose) = comparison(op);
    kind.is_equality().then_some((
        value,
        Absence::matching(state, loose),
        kind == CompareKind::Ne,
    ))
}

/// The `undefined` a destructuring default's test, [Expr::IsUndefinedOrBareNan], compares with.
static UNDEFINED: Expr = Expr::Undefined;

#[derive(Clone, Copy)]
pub(crate) struct Branch {
    execution: Execution,
    depth: usize,
    kills: usize,
}

/// What one arm of a branch leaves behind: the facts it still holds and the kills it made.
pub(crate) struct Arm<'s> {
    execution: Execution,
    facts: Vec<Guard<'s>>,
    kills: Vec<usize>,
}

/// Branches remember both the guards in scope and the invalidations before entry.
#[derive(Default)]
pub(crate) struct Guards<'s> {
    pub(crate) execution: Execution,
    stack: Vec<Guard<'s>>,
    /// Short-circuit tests whose right operand invalidated a fact from the left.
    invalidated: Vec<&'s Expr>,
    /// Stack indices in the order they became invalid.
    kills: Vec<usize>,
}

impl<'s> Guards<'s> {
    pub(crate) fn is_empty(&self) -> bool {
        self.kills.len() == self.stack.len()
    }

    pub(crate) fn clear(&mut self) {
        self.execution = Execution::Initial;
        self.stack.clear();
        self.invalidated.clear();
        self.kills.clear();
    }

    pub(crate) fn truncate(&mut self, mark: Branch) {
        self.execution = mark.execution;
        self.stack.truncate(mark.depth);
        self.kills.retain(|&index| index < mark.depth);
    }

    fn push(&mut self, path: Path<'s>, fact: Fact<'s>) {
        self.stack.push(Guard { path, fact });
    }

    fn facts<'a>(
        &'a self,
        path: &'a Path<'s>,
    ) -> impl DoubleEndedIterator<Item = Fact<'s>> + Clone + 'a {
        self.stack
            .iter()
            .enumerate()
            .filter(move |(i, g)| &g.path == path && !self.kills.contains(i))
            .map(|(_, g)| g.fact)
    }

    pub(crate) fn tags<'a>(
        &'a self,
        path: &'a Path<'s>,
        discriminant: Discriminant<'s>,
    ) -> impl Iterator<Item = (&'s str, bool)> + Clone + 'a {
        self.facts(path).filter_map(move |fact| match fact {
            Fact::Tag(d, tag, equal) if d == discriminant => Some((tag, equal)),
            _ => None,
        })
    }

    pub(crate) fn properties<'a>(
        &'a self,
        path: &'a Path<'s>,
    ) -> impl Iterator<Item = (&'s str, &'s str, bool)> + Clone + 'a {
        self.facts(path).filter_map(|fact| match fact {
            Fact::Tag(Discriminant::Property(name), label, equal) => Some((name, label, equal)),
            _ => None,
        })
    }

    // Branch joins intersect individual facts. For example, both
    // `if (x)` and `if (x !== null)` rule out null.
    pub(crate) fn exclude(&mut self, path: Path<'s>, states: Absence) {
        if states.admits(perry_mir::Absent::Null) {
            self.push(path.clone(), Fact::NotNull);
        }
        if states.admits(perry_mir::Absent::Undefined) {
            self.push(path, Fact::Defined);
        }
    }

    /// The absence states the guards exclude for the value `path` reads.
    pub(crate) fn excluded(&self, path: &Path<'s>) -> Option<Absence> {
        self.facts(path)
            .filter_map(|fact| match fact {
                Fact::NotNull => Some(Absence::Null),
                Fact::Defined => Some(Absence::Undefined),
                Fact::Array(true) => Some(Absence::Both),
                _ => None,
            })
            .reduce(Absence::join)
    }

    pub(crate) fn array(&self, path: &Path<'s>) -> Option<bool> {
        self.facts(path).find_map(|fact| match fact {
            Fact::Array(truth) => Some(truth),
            _ => None,
        })
    }

    pub(crate) fn presence(&self, read: &Expr) -> Option<Presence> {
        let Expr::IndexGet { object, index, .. } = read else {
            return None;
        };
        let (Expr::LocalGet(base), Expr::LocalGet(key)) = (object.as_ref(), index.as_ref()) else {
            return None;
        };
        self.facts(&Path::local(*base)).find_map(|fact| match fact {
            Fact::Present(k, presence) if k == *key => Some(presence),
            _ => None,
        })
    }

    /// A short-circuit expression can be tested again as a whole after its
    /// right operand has changed a value tested by the left.
    pub(crate) fn finish_logical(&mut self, left: &'s Expr, start: Branch, right: Branch) {
        if self
            .kills
            .iter()
            .any(|index| (start.depth..right.depth).contains(index))
        {
            self.invalidated.push(left);
        }
        self.truncate(start);
    }

    pub(crate) fn condition(&mut self, condition: &'s Expr, truth: bool) {
        match condition {
            Expr::Sequence(parts) => {
                if let Some(last) = parts.last() {
                    self.condition(last, truth);
                }
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => self.condition(operand, !truth),
            Expr::Logical {
                op, left, right, ..
            } if matches!((op, truth), (LogicalOp::And, true) | (LogicalOp::Or, false)) => {
                if !self
                    .invalidated
                    .iter()
                    .any(|&test| std::ptr::eq(test, left.as_ref()))
                {
                    self.condition(left, truth);
                }
                self.condition(right, truth);
            }
            _ => self.test(condition, truth),
        }
    }

    fn test(&mut self, test: &'s Expr, truth: bool) {
        let (op, left, right) = match test {
            Expr::Compare {
                op, left, right, ..
            } => (*op, left.as_ref(), right.as_ref()),
            Expr::IsUndefinedOrBareNan(value) => (CompareOp::Eq, value.as_ref(), &UNDEFINED),
            Expr::In { object, property } if truth => {
                if let (Expr::LocalGet(base), Expr::LocalGet(key)) =
                    (object.as_ref(), property.as_ref())
                {
                    self.push(Path::local(*base), Fact::Present(*key, Presence::InChain));
                }
                return;
            }
            Expr::Call { callee, args, .. }
                if truth
                    && let Expr::ExternFuncRef { name, .. } = callee.as_ref()
                    && crate::modules::runtime_member(name) == Some("json_enumerable_property")
                    && let [Expr::LocalGet(base), Expr::LocalGet(key)] = args.as_slice() =>
            {
                self.push(Path::local(*base), Fact::Present(*key, Presence::Own));
                return;
            }
            Expr::ArrayIsArray(value) => {
                if let Expr::LocalGet(local) = value.as_ref() {
                    self.push(Path::local(*local), Fact::Array(truth));
                }
                return;
            }
            Expr::InstanceOf {
                expr, ty, ty_expr, ..
            } => {
                let (class, binding) = crate::hir_compat::instance_class(ty, ty_expr.as_deref());
                if let Expr::LocalGet(local) = expr.as_ref()
                    && binding.is_none()
                {
                    self.push(
                        Path::local(*local),
                        Fact::Tag(Discriminant::InstanceOf, class, truth),
                    );
                }
                return;
            }
            Expr::LocalGet(local) if truth => {
                self.exclude(Path::local(*local), Absence::Both);
                return;
            }
            _ => return,
        };
        match op {
            CompareOp::Eq => self.equality(left, right, truth),
            CompareOp::Ne => self.equality(left, right, !truth),
            CompareOp::Lt if truth => self.order(left, right, true),
            CompareOp::Lt => self.order(right, left, false),
            CompareOp::Le if truth => self.order(left, right, false),
            CompareOp::Le => self.order(right, left, true),
            CompareOp::Gt if truth => self.order(right, left, true),
            CompareOp::Gt => self.order(left, right, false),
            CompareOp::Ge if truth => self.order(right, left, false),
            CompareOp::Ge => self.order(left, right, true),
            _ => {}
        }
        if let Some((tested, absence, excluded_when)) = absence_test(op, left, right)
            && truth == excluded_when
            && let Some(path) = path(tested)
        {
            self.exclude(path, absence);
        }
    }

    fn order(&mut self, smaller: &'s Expr, larger: &'s Expr, strict: bool) {
        for (limited, side, value) in [
            (smaller, Side::Below, larger),
            (larger, Side::Above, smaller),
        ] {
            if let Expr::LocalGet(local) = limited {
                let limit = Limit {
                    side,
                    strict,
                    value,
                };
                self.push(Path::local(*local), Fact::Limited(limit));
            }
        }
    }

    pub(crate) fn limits(&self, local: LocalId) -> Vec<Limit<'s>> {
        self.facts(&Path::local(local))
            .filter_map(|fact| match fact {
                Fact::Limited(limit) => Some(limit),
                _ => None,
            })
            .collect()
    }

    pub(crate) fn limits_of(&mut self, condition: &'s Expr) {
        let start = self.stack.len();
        self.condition(condition, true);
        let limits = self
            .stack
            .split_off(start)
            .into_iter()
            .filter(|guard| matches!(guard.fact, Fact::Limited(_)));
        self.stack.extend(limits);
    }

    /// Record the guards of entering case `index` from the switch test rather than by falling
    /// through: its test equals the discriminant, or for `default` no test does.
    pub(crate) fn switch_case(
        &mut self,
        discriminant: &'s Expr,
        cases: &'s [SwitchCase],
        index: usize,
    ) {
        match cases.get(index).and_then(|case| case.test.as_ref()) {
            Some(test) => self.equality(discriminant, test, true),
            None => {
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
            ) => (object, tag, Discriminant::Property(property)),
            (Expr::TypeOf(object), Expr::String(tag))
            | (Expr::String(tag), Expr::TypeOf(object)) => (object, tag, Discriminant::TypeOf),
            _ => return,
        };
        if let Some(path) = path(object) {
            self.push(path, Fact::Tag(discriminant, tag.as_str(), equal));
        }
    }

    pub(crate) fn store(&mut self, local: LocalId, name: &'s str, value: ExprIdx) {
        self.push(Path::local(local), Fact::Stored(name, value));
    }

    pub(crate) fn stored(&self, local: LocalId, name: &str) -> Option<ExprIdx> {
        self.facts(&Path::local(local))
            .rev()
            .find_map(|fact| match fact {
                Fact::Stored(key, value) if key == name => Some(value),
                _ => None,
            })
    }

    pub(crate) fn bound_index(&mut self, local: LocalId, bound: IndexBound) {
        self.push(Path::local(local), Fact::Index(bound));
    }

    pub(crate) fn index_bound(&self, expr: &Expr) -> Option<IndexBound> {
        let Expr::LocalGet(local) = expr else {
            return None;
        };
        self.facts(&Path::local(*local))
            .rev()
            .find_map(|fact| match fact {
                Fact::Index(limit) => Some(limit),
                _ => None,
            })
    }

    pub(crate) fn mark_assigned(&mut self, local: LocalId) {
        if !self.was_assigned(local) {
            self.push(Path::local(local), Fact::Assigned);
        }
    }

    pub(crate) fn was_assigned(&self, local: LocalId) -> bool {
        self.facts(&Path::local(local))
            .any(|fact| matches!(fact, Fact::Assigned))
    }

    /// A numeric decrement preserves an upper bound from `i < array.length`.
    pub(crate) fn invalidate_binding(&mut self, local: LocalId, decrement: bool) {
        self.invalidate(|guard| {
            (guard.path.root() == local
                && match guard.fact {
                    Fact::Assigned => false,
                    Fact::Index(IndexBound::Length(_))
                    | Fact::Limited(Limit {
                        side: Side::Below, ..
                    }) => !decrement,
                    _ => true,
                })
                || matches!(guard.fact, Fact::Present(key, _) if key == local)
        });
    }

    pub(crate) fn invalidate_writes(
        &mut self,
        mut affected: impl FnMut(LocalId, &[&str], Option<&str>) -> bool,
    ) {
        self.invalidate(|guard| {
            let tag = match guard.fact {
                Fact::Assigned => return false,
                Fact::Present(..) => return true,
                Fact::Tag(Discriminant::Property(name), ..) | Fact::Stored(name, _) => Some(name),
                _ => None,
            };
            affected(guard.path.root(), &guard.path.1, tag)
        });
    }

    fn invalidate(&mut self, mut affected: impl FnMut(&Guard<'_>) -> bool) {
        for (index, guard) in self.stack.iter().enumerate() {
            if !self.kills.contains(&index) && affected(guard) {
                self.kills.push(index);
            }
        }
    }

    pub(crate) fn assigned(
        &mut self,
        local: LocalId,
        value: &'s Expr,
        fields: impl FnOnce() -> Option<&'s [ClassField]>,
        type_of: Option<&'s str>,
    ) {
        let fact = match type_of {
            Some(tag) => Fact::Tag(Discriminant::TypeOf, tag, true),
            None => match literal_tag(value, fields) {
                Some(tag) => Fact::Tag(Discriminant::Property("tag"), tag, true),
                None => return,
            },
        };
        self.push(Path::local(local), fact);
    }

    pub(crate) fn branch(&self) -> Branch {
        Branch {
            depth: self.stack.len(),
            execution: self.execution,
            kills: self.kills.len(),
        }
    }

    /// End the arm entered at `branch`, so the next arm starts from the guards before it.
    pub(crate) fn other_arm(&mut self, branch: Branch) -> Arm<'s> {
        let facts = self
            .stack
            .drain(branch.depth..)
            .enumerate()
            .filter_map(|(i, guard)| (!self.kills.contains(&(branch.depth + i))).then_some(guard))
            .collect();
        Arm {
            execution: std::mem::replace(&mut self.execution, branch.execution),
            facts,
            kills: self
                .kills
                .drain(branch.kills..)
                .filter(|&index| index < branch.depth)
                .collect(),
        }
    }

    /// Only facts established by every arm that reaches the join survive.
    pub(crate) fn join(
        &mut self,
        branch: Branch,
        then: Arm<'s>,
        then_reaches: bool,
        else_reaches: bool,
    ) {
        let otherwise = self.other_arm(branch);
        if then_reaches {
            self.kills.extend(then.kills);
        }
        if else_reaches {
            for index in otherwise.kills {
                if !self.kills.contains(&index) {
                    self.kills.push(index);
                }
            }
        }
        match (then_reaches, else_reaches) {
            (true, false) => {
                self.execution = then.execution;
                self.stack.extend(then.facts);
            }
            (false, true) => {
                self.execution = otherwise.execution;
                self.stack.extend(otherwise.facts);
            }
            (true, true) => {
                if then.execution == otherwise.execution {
                    self.execution = then.execution;
                }
                self.stack.extend(
                    then.facts
                        .into_iter()
                        .filter(|fact| otherwise.facts.contains(fact)),
                );
            }
            (false, false) => {}
        }
    }
}
