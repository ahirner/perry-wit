//! Facts a branch condition proves about the values read in each arm, recovered from source
//! guards because Perry HIR carries no flow-sensitive types.
use crate::Absence;
use perry_hir::{
    ir::{ClassField, CompareOp, Expr, LogicalOp, SwitchCase, UnaryOp},
    types::LocalId,
};
use perry_mir::CompareKind;

pub(crate) fn comparison(op: CompareOp) -> (CompareKind, bool) {
    use CompareKind::*;
    match op {
        CompareOp::Eq => (Eq, false),
        CompareOp::Ne => (Ne, false),
        CompareOp::LooseEq => (Eq, true),
        CompareOp::LooseNe => (Ne, true),
        CompareOp::Lt => (Lt, false),
        CompareOp::Le => (Le, false),
        CompareOp::Gt => (Gt, false),
        CompareOp::Ge => (Ge, false),
    }
}

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub(crate) enum Segment<'s> {
    Field(&'s str),
    Item(u32),
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(crate) struct Path<'s>(Option<LocalId>, Vec<Segment<'s>>);

impl<'s> Path<'s> {
    /// The path of the local itself.
    pub(crate) fn local(id: LocalId) -> Self {
        Self(Some(id), Vec::new())
    }

    pub(crate) fn field(mut self, name: &'s str) -> Self {
        self.1.push(Segment::Field(name));
        self
    }

    pub(crate) fn item(mut self, index: u32) -> Self {
        self.1.push(Segment::Item(index));
        self
    }

    fn root(&self) -> Option<LocalId> {
        self.0
    }
}

/// The access path `expr` reads, or `None` when it is not a local or a property chain on one.
pub(crate) fn path(expr: &Expr) -> Option<Path<'_>> {
    match expr {
        Expr::LocalGet(id) => Some(Path::local(*id)),
        Expr::This => Some(Path(None, Vec::new())),
        Expr::PropertyGet {
            object, property, ..
        } => Some(path(object)?.field(property)),
        Expr::IndexGet { object, index, .. } => {
            let item = crate::hir_compat::literal_index(index)?;
            Some(path(object)?.item(item))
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
    Tag(Discriminant<'s>, &'s str, bool),
    Array(bool),
    Present(LocalId, Presence),
    Assigned,
    NotNull,
    Defined,
}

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

#[derive(Clone, Copy)]
pub(crate) struct Branch {
    suspended: bool,
    depth: usize,
    kills: usize,
}

/// What one arm of a branch leaves behind: the facts it still holds and the kills it made.
pub(crate) struct Arm<'s> {
    suspended: bool,
    facts: Vec<Guard<'s>>,
    kills: Vec<usize>,
}

impl Arm<'_> {
    pub(crate) fn reaching(self, completions: u8) -> Option<Self> {
        (completions & crate::completion::FALLTHROUGH != 0).then_some(self)
    }
}

/// Branches remember both the guards in scope and the invalidations before entry.
#[derive(Default)]
pub(crate) struct Guards<'s> {
    suspended: bool,
    stack: Vec<Guard<'s>>,
    /// Short-circuit tests whose right operand invalidated a fact from the left.
    invalidated: Vec<&'s Expr>,
    /// Stack indices in the order they became invalid.
    kills: Vec<usize>,
}

impl<'s> Guards<'s> {
    pub(crate) fn suspended(&self) -> bool {
        self.suspended
    }
    pub(crate) fn suspend(&mut self) {
        self.suspended = true;
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.kills.len() == self.stack.len()
    }

    pub(crate) fn clear(&mut self) {
        self.suspended = false;
        self.stack.clear();
        self.invalidated.clear();
        self.kills.clear();
    }

    pub(crate) fn truncate(&mut self, mark: Branch) {
        self.suspended = mark.suspended;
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
                Fact::Array(true) | Fact::Tag(Discriminant::Property(_), ..) => Some(Absence::Both),
                _ => None,
            })
            .reduce(perry_mir::join::Monotone::join)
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
                    && perry_input::names::runtime_member(name)
                        == Some("json_enumerable_property")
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
            _ => {
                if truth && let Some(path) = path(test) {
                    self.exclude(path, Absence::Both);
                }
                return;
            }
        };
        match op {
            CompareOp::Eq => self.equality(left, right, truth),
            CompareOp::Ne => self.equality(left, right, !truth),
            _ => {}
        }
        if let Some((tested, absence, excluded_when)) = absence_test(op, left, right)
            && truth == excluded_when
            && let Some(path) = path(tested)
        {
            self.exclude(path, absence);
        }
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

    pub(crate) fn mark_assigned(&mut self, local: LocalId) {
        if !self.was_assigned(local) {
            self.push(Path::local(local), Fact::Assigned);
        }
    }

    pub(crate) fn reset(&mut self, local: LocalId) {
        self.invalidate(|guard| {
            guard.path.root() == Some(local)
                || matches!(guard.fact, Fact::Present(key, _) if key == local)
        });
    }

    pub(crate) fn was_assigned(&self, local: LocalId) -> bool {
        self.facts(&Path::local(local))
            .any(|fact| matches!(fact, Fact::Assigned))
    }

    pub(crate) fn invalidate_binding(&mut self, local: LocalId) {
        self.invalidate(|guard| {
            guard.path.root() == Some(local) && guard.fact != Fact::Assigned
                || matches!(guard.fact, Fact::Present(key, _) if key == local)
        });
    }

    pub(crate) fn invalidate_writes(
        &mut self,
        mut affected: impl FnMut(Option<LocalId>, &[Segment<'_>], Option<Segment<'_>>) -> bool,
    ) {
        self.invalidate(|guard| {
            let tag = match guard.fact {
                Fact::Assigned => return false,
                Fact::Present(..) => return true,
                Fact::Tag(Discriminant::Property(name), ..) => Some(Segment::Field(name)),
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
            suspended: self.suspended,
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
            suspended: std::mem::replace(&mut self.suspended, branch.suspended),
            facts,
            kills: self
                .kills
                .drain(branch.kills..)
                .filter(|&index| index < branch.depth)
                .collect(),
        }
    }

    /// Only facts established by every arm that reaches the join survive.
    pub(crate) fn join(&mut self, reaching: impl IntoIterator<Item = Arm<'s>>) {
        let joined = reaching.into_iter().reduce(|mut joined, arm| {
            joined.suspended &= arm.suspended;
            joined.facts.retain(|fact| arm.facts.contains(fact));
            for index in arm.kills {
                if !joined.kills.contains(&index) {
                    joined.kills.push(index);
                }
            }
            joined
        });
        if let Some(joined) = joined {
            self.suspended = joined.suspended;
            self.stack.extend(joined.facts);
            self.kills.extend(joined.kills);
        }
    }
}
