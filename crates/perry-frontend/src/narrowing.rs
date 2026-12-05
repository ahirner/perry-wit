//! Facts a branch condition proves about the values read in each arm, recovered from source
//! guards because Perry HIR carries no flow-sensitive types.
use crate::Absence;
use perry_hir::{
    ir::{ClassField, CompareOp, Expr, LogicalOp, SwitchCase, UnaryOp},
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

#[derive(Clone, Copy)]
enum Fact<'s> {
    Tag(Discriminant, &'s str, bool),
    Excludes(Absence),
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

struct Guard<'s> {
    path: Path<'s>,
    fact: Fact<'s>,
    killed: bool,
    /// The operand that the `&&`, `||` or `?:` expression of this guard's condition evaluates
    /// under it; `None` for a statement's condition.
    operand: Option<&'s Expr>,
}

/// How evaluating an expression proceeds up to a given read.
enum Reach {
    Read,
    Pure,
    Effect,
}

/// Whether evaluating `expr` performs `read` before anything that may run guest code or write
/// a property. A property read counts as neither: should a getter change the value, the
/// checked conversion of the narrowed read throws. A `typeof` operand is not narrowed.
fn reaches(expr: &Expr, read: &Expr) -> Reach {
    let sequence = |parts: &mut dyn Iterator<Item = &Expr>| {
        parts
            .map(|part| reaches(part, read))
            .find(|reach| !matches!(reach, Reach::Pure))
            .unwrap_or(Reach::Pure)
    };
    let call = |reach| match reach {
        Reach::Pure => Reach::Effect,
        reach => reach,
    };
    if std::ptr::eq(expr, read) {
        return Reach::Read;
    }
    match expr {
        Expr::LocalGet(_)
        | Expr::Undefined
        | Expr::Null
        | Expr::Bool(_)
        | Expr::Number(_)
        | Expr::String(_)
        | Expr::TypeOf(_) => Reach::Pure,
        Expr::PropertyGet { object, .. }
        | Expr::Unary {
            op: UnaryOp::Not,
            operand: object,
        } => reaches(object, read),
        Expr::Compare {
            op: CompareOp::Eq | CompareOp::Ne,
            left,
            right,
            ..
        }
        | Expr::Logical { left, right, .. } => {
            sequence(&mut [left, right].into_iter().map(|e| &**e))
        }
        Expr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => match reaches(condition, read) {
            Reach::Pure => match (reaches(then_expr, read), reaches(else_expr, read)) {
                (Reach::Read, _) | (_, Reach::Read) => Reach::Read,
                (Reach::Pure, Reach::Pure) => Reach::Pure,
                _ => Reach::Effect,
            },
            reach => reach,
        },
        Expr::Call { callee, args, .. } => {
            call(sequence(&mut std::iter::once(&**callee).chain(args)))
        }
        Expr::NativeMethodCall {
            object: Some(object),
            args,
            ..
        } => call(sequence(&mut std::iter::once(&**object).chain(args))),
        _ => Reach::Effect,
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

/// What one arm of a branch leaves behind: the facts it still holds and the kills it made.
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
            operand: None,
        });
    }

    fn facts<'a>(&'a self, path: &'a Path<'s>) -> impl Iterator<Item = Fact<'s>> + Clone + 'a {
        self.stack
            .iter()
            .filter(move |g| !g.killed && &g.path == path)
            .map(|g| g.fact)
    }

    /// The primitive `typeof` tag a guard asserts for the path `expr` reads, which narrows a
    /// dynamic value read there to that primitive. Assignments end the guards on a local. A
    /// guard on a property path holds only for the reads of its operand that
    /// [`reaches`] performs before anything could change the property.
    pub(crate) fn primitive(&self, expr: &'s Expr) -> Option<&'s str> {
        let path = path(expr)?;
        let local = path.1.is_empty();
        self.stack
            .iter()
            .filter(|guard| !guard.killed && guard.path == path)
            .find_map(|guard| match guard.fact {
                Fact::Tag(Discriminant::TypeOf, tag @ ("string" | "number" | "boolean"), true)
                    if local
                        || guard.operand.is_some_and(|operand| {
                            matches!(reaches(operand, expr), Reach::Read)
                        }) =>
                {
                    Some(tag)
                }
                _ => None,
            })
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

    /// The absence states the guards exclude for the value `path` reads.
    pub(crate) fn excluded(&self, path: &Path<'s>) -> Option<Absence> {
        self.facts(path)
            .filter_map(|fact| match fact {
                Fact::Excludes(state) => Some(state),
                _ => None,
            })
            .reduce(Absence::join)
    }

    /// Record the tag guards and absence exclusions `condition` establishes where it evaluates
    /// to `truth`.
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

    /// Record the guards `condition` establishes where it evaluates to `truth`, for evaluating
    /// `operand`, the other operand of its `&&`, `||` or `?:` expression.
    pub(crate) fn operand_condition(
        &mut self,
        condition: &'s Expr,
        truth: bool,
        operand: &'s Expr,
    ) {
        let start = self.stack.len();
        self.condition(condition, truth);
        for guard in self.stack.iter_mut().skip(start) {
            guard.operand = Some(operand);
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
        for (index, guard) in self.stack.iter_mut().enumerate() {
            if !guard.killed && guard.path.root() == local {
                guard.killed = true;
                self.kills.push(index);
            }
        }
    }

    /// After `local = value`, end its guards. The value's `typeof`, when the caller knows it,
    /// or else the tag of a variant literal guards the local from here on. `fields` names a
    /// constructor's literal fields.
    pub(crate) fn assigned(
        &mut self,
        local: LocalId,
        value: &'s Expr,
        fields: impl FnOnce() -> Option<&'s [ClassField]>,
        type_of: Option<&'s str>,
    ) {
        self.assign(local);
        let fact = match type_of {
            Some(tag) => Fact::Tag(Discriminant::TypeOf, tag, true),
            None => match literal_tag(value, fields) {
                Some(tag) => Fact::Tag(Discriminant::Tag, tag, true),
                None => return,
            },
        };
        self.push(Path::local(local), fact);
    }

    pub(crate) fn branch(&self) -> Branch {
        Branch {
            depth: self.depth(),
            kills: self.kills.len(),
        }
    }

    /// End the arm entered at `branch`, so the next arm starts from the guards before it.
    pub(crate) fn other_arm(&mut self, branch: Branch) -> Arm<'s> {
        let facts = self
            .stack
            .drain(branch.depth..)
            .filter(|guard| !guard.killed)
            .collect();
        self.kills.retain(|&index| index < branch.depth);
        Arm {
            facts,
            kills: self.revive(branch.kills),
        }
    }

    /// Merge the two arms of `branch` at their join. The kills of every arm that reaches the
    /// join persist; when only one arm reaches it, its facts do too.
    pub(crate) fn join(
        &mut self,
        branch: Branch,
        then: Arm<'s>,
        then_reaches: bool,
        else_reaches: bool,
    ) {
        let otherwise = self.other_arm(branch);
        for arm in [(&then, then_reaches), (&otherwise, else_reaches)] {
            if !arm.1 {
                continue;
            }
            for &index in &arm.0.kills {
                if let Some(guard) = self.stack.get_mut(index)
                    && !guard.killed
                {
                    guard.killed = true;
                    self.kills.push(index);
                }
            }
        }
        match (then_reaches, else_reaches) {
            (true, false) => self.stack.extend(then.facts),
            (false, true) => self.stack.extend(otherwise.facts),
            _ => {}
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
