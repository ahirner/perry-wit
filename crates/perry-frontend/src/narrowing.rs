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

/// The first read in the true arm of `key in array` has no intervening call or write.
pub(crate) fn present_element<'s>(
    condition: &Expr,
    body: &'s [perry_hir::ir::Stmt],
) -> Option<&'s Expr> {
    use perry_hir::ir::Stmt;
    let Expr::In { property, object } = condition else {
        return None;
    };
    let value = match body.first()? {
        Stmt::Let {
            init: Some(value), ..
        }
        | Stmt::Return(Some(value), _) => value,
        _ => return None,
    };
    let Expr::IndexGet {
        object: base,
        index,
        ..
    } = value
    else {
        return None;
    };
    let same_local =
        |a: &Expr, b: &Expr| matches!((a, b), (Expr::LocalGet(a), Expr::LocalGet(b)) if a == b);
    (same_local(object, base) && same_local(property, index)).then_some(value)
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

/// The class or tag a narrowing guard tests.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Discriminant<'s> {
    TypeOf,
    InstanceOf,
    Property(&'s str),
}

#[derive(Clone, Copy)]
enum Fact<'s> {
    Tag(Discriminant<'s>, &'s str, bool),
    Array(bool),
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

/// The `undefined` a destructuring default's test, [Expr::IsUndefinedOrBareNan], compares with.
static UNDEFINED: Expr = Expr::Undefined;

fn implied_tests<'s>(condition: &'s Expr, truth: bool, visit: &mut impl FnMut(&'s Expr, bool)) {
    match condition {
        Expr::Sequence(parts) => {
            if let Some(last) = parts.last() {
                implied_tests(last, truth, visit);
            }
        }
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => implied_tests(operand, !truth, visit),
        Expr::Logical {
            op, left, right, ..
        } if matches!((op, truth), (LogicalOp::And, true) | (LogicalOp::Or, false)) => {
            implied_tests(left, truth, visit);
            implied_tests(right, truth, visit);
        }
        _ => visit(condition, truth),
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
        });
    }

    fn facts<'a>(&'a self, path: &'a Path<'s>) -> impl Iterator<Item = Fact<'s>> + Clone + 'a {
        self.stack
            .iter()
            .filter(move |g| !g.killed && &g.path == path)
            .map(|g| g.fact)
    }

    /// The primitive `typeof` tag a guard asserts for the local `expr` reads, which narrows a
    /// dynamic value read there to that primitive. Assignments end the guards on a local. A
    /// property read stays dynamic, since a getter may return another value on each read.
    pub(crate) fn primitive(&self, expr: &'s Expr) -> Option<&'s str> {
        let Expr::LocalGet(local) = expr else {
            return None;
        };
        self.tags(&Path::local(*local), Discriminant::TypeOf)
            .find(|&(tag, equal)| {
                equal && matches!(tag, "string" | "number" | "boolean" | "bigint")
            })
            .map(|(tag, _)| tag)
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

    /// The absence states the guards exclude for the value `path` reads.
    pub(crate) fn excluded(&self, path: &Path<'s>) -> Option<Absence> {
        self.facts(path)
            .filter_map(|fact| match fact {
                Fact::Excludes(state) => Some(state),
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

    /// Record the tag guards and absence exclusions `condition` establishes where it evaluates
    /// to `truth`.
    pub(crate) fn condition(&mut self, condition: &'s Expr, truth: bool) {
        implied_tests(condition, truth, &mut |test, truth| {
            let (op, left, right) = match test {
                Expr::Compare {
                    op, left, right, ..
                } => (*op, left.as_ref(), right.as_ref()),
                Expr::IsUndefinedOrBareNan(value) => (CompareOp::Eq, value.as_ref(), &UNDEFINED),
                Expr::ArrayIsArray(value) => {
                    if let Expr::LocalGet(local) = value.as_ref() {
                        self.push(Path::local(*local), Fact::Array(truth));
                    }
                    return;
                }
                Expr::InstanceOf {
                    expr, ty, ty_expr, ..
                } => {
                    let (class, binding) =
                        crate::hir_compat::instance_class(ty, ty_expr.as_deref());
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
                    self.push(Path::local(*local), Fact::Excludes(Absence::Both));
                    return;
                }
                _ => return,
            };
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
                Some(tag) => Fact::Tag(Discriminant::Property("tag"), tag, true),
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
