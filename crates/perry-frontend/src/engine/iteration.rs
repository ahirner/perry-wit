//! Recognize Perry's compiler-owned dense-array iterator records.
use perry_hir::{
    ir::{CompareOp, Expr, Stmt},
    types::LocalId,
};
use perry_input::hir_compat::{Access, MemberKey, Reference};

use crate::engine::types::{IdxVec, LocalFlags, LocalIdx, LocalInfo, TemplateId};

#[derive(Default)]
pub(crate) struct Locals<'h> {
    rows: IdxVec<LocalIdx, LocalInfo<'h>>,
    ids: Vec<LocalSlot>,
    elements: Vec<Element<'h>>,
}

impl<'h> std::ops::Index<LocalIdx> for Locals<'h> {
    type Output = LocalInfo<'h>;
    fn index(&self, id: LocalIdx) -> &Self::Output {
        &self.rows[id]
    }
}
impl std::ops::IndexMut<LocalIdx> for Locals<'_> {
    fn index_mut(&mut self, id: LocalIdx) -> &mut Self::Output {
        &mut self.rows[id]
    }
}
#[derive(Clone, Copy, Default)]
enum LocalSlot {
    #[default]
    Vacant,
    Reserved {
        owner: TemplateId,
        guarded: bool,
    },
    Bound(LocalIdx),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Binding {
    ClassCell(crate::engine::types::NameId),
    Element,
    Step,
    Guard,
    Expanded,
    Temporary,
    YieldedValue,
}

pub(crate) enum RecordExpr<'a> {
    Value(&'a Expr),
    Payload(LocalId, &'a Expr),
    RequireObject(&'a Expr),
    Length(&'a Expr),
    RestAppend(&'a Expr, &'a Expr),
    Close {
        source: &'a Expr,
        done: &'a Expr,
        abrupt: bool,
    },
}

#[derive(Clone, Copy)]
pub(crate) enum Availability<'a> {
    Test(&'a Expr),
    Known(bool),
}

#[derive(Clone, Copy)]
pub(crate) struct Element<'a> {
    pub(crate) id: LocalId,
    pub(crate) value: &'a Expr,
    pub(crate) advance: Option<&'a Expr>,
    pub(crate) done: LocalId,
    pub(crate) condition: &'a Expr,
    pub(crate) available: Availability<'a>,
}

pub(crate) fn selected_operand(expr: &Expr, arm: usize) -> Option<(Option<&Expr>, &Expr)> {
    match expr {
        Expr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => Some((
            Some(condition),
            if arm == 1 { then_expr } else { else_expr },
        )),
        Expr::Logical { left, right, .. }
        | Expr::Binary { left, right, .. }
        | Expr::Compare { left, right, .. }
        | Expr::ObjectIs(left, right) => Some(if arm == 1 {
            (Some(left), right)
        } else {
            (None, left)
        }),
        _ => None,
    }
}

fn runtime(expr: &Expr) -> Option<(&str, &[Expr])> {
    match expr {
        Expr::NativeMethodCall {
            module,
            class_name: None,
            object: None,
            method,
            args,
            ..
        } if module == "__perry_runtime" => Some((method, args)),
        _ => None,
    }
}

pub(crate) fn is_destructured_literal(expr: &Expr) -> bool {
    matches!(runtime(expr), Some(("arrayRecordLiteral", _)))
}

/// Perry emits indexed reads for both [x] = iterator and iterator[0].
pub(crate) fn is_iterated(key: MemberKey<'_>) -> bool {
    matches!(key, MemberKey::Computed(expr, _) if matches!(runtime(expr), Some(("arrayRecordIndex", _))))
}

pub(super) fn scales(id: LocalId, value: &Expr) -> bool {
    use perry_hir::ir::BinaryOp::{Add, Mul, Pow, Shl};
    let same = |operand: &Expr| matches!(operand, Expr::LocalGet(other) if *other == id);
    match value {
        Expr::NumberCoerce(value) => scales(id, value),
        Expr::Binary {
            op: Mul | Pow | Shl,
            left,
            right,
            ..
        }
        | Expr::MathPow(left, right) => same(left) || same(right),
        Expr::Binary {
            op: Add,
            left,
            right,
            ..
        } => same(left) && same(right),
        _ => false,
    }
}

/// The number that constant arithmetic spells, to choose a layout and never to replace the value.
pub(crate) fn spelled_number(expr: &Expr) -> Option<f64> {
    use perry_hir::ir::BinaryOp::{Add, Mul, Pow, Sub};
    let (op, left, right) = match expr {
        Expr::Number(n) => return Some(*n),
        Expr::Integer(n) => return Some(*n as f64),
        Expr::String(name) => return perry_mir::array_index(name.as_bytes()).map(f64::from),
        Expr::NumberCoerce(value) => return spelled_number(value),
        Expr::MathPow(base, exponent) => (Pow, base, exponent),
        Expr::Binary {
            op, left, right, ..
        } => (*op, left, right),
        _ => return None,
    };
    let (left, right) = (spelled_number(left)?, spelled_number(right)?);
    match op {
        Add => Some(left + right),
        Sub => Some(left - right),
        Mul => Some(left * right),
        Pow => Some(left.powf(right)),
        _ => None,
    }
}

fn compared_bool(expr: &Expr) -> Option<(&Expr, bool)> {
    match expr {
        Expr::Compare {
            op: CompareOp::Eq,
            left,
            right,
            ..
        } if let Expr::Bool(value) = **right => Some((left, value)),
        _ => None,
    }
}

fn definition(stmt: &Stmt) -> Option<(LocalId, &Expr)> {
    match stmt {
        Stmt::Let {
            id,
            init: Some(value),
            ..
        } => Some((*id, value)),
        Stmt::Expr(Expr::LocalSet(id, value)) => Some((*id, value)),
        _ => None,
    }
}

pub(crate) struct Iteration<'a> {
    pub(crate) binding: LocalId,
    pub(crate) source: &'a Expr,
}

impl<'h> Locals<'h> {
    pub(crate) fn for_of<'a>(&self, init: Option<&'a Stmt>) -> Option<Iteration<'a>> {
        let Stmt::Let {
            id,
            init: Some(source),
            ..
        } = init?
        else {
            return None;
        };
        matches!(self.binding(*id), Some(Binding::Element)).then_some(Iteration {
            binding: *id,
            source,
        })
    }

    pub(crate) fn slots<T: Clone>(&self) -> IdxVec<LocalIdx, Option<T>> {
        self.rows.filled(None)
    }
    pub(super) fn iter(&self) -> impl Iterator<Item = &LocalInfo<'h>> {
        self.rows.iter()
    }
    pub(super) fn iter_mut(&mut self) -> impl Iterator<Item = &mut LocalInfo<'h>> {
        self.rows.as_mut_slice().iter_mut()
    }

    pub(crate) fn index(&self, id: LocalId) -> Option<LocalIdx> {
        match self.ids.get(id as usize)? {
            LocalSlot::Bound(index) => Some(*index),
            _ => None,
        }
    }

    pub(crate) fn reserve_ids(&mut self, len: usize) {
        if self.ids.len() < len {
            self.ids.resize(len, LocalSlot::Vacant);
        }
    }

    pub(crate) fn next_id(&self) -> LocalId {
        self.ids.len() as LocalId
    }

    pub(crate) fn reserve(&mut self, id: LocalId, owner: TemplateId, guarded: bool) {
        self.reserve_ids(id as usize + 1);
        match self.ids.get_mut(id as usize) {
            Some(slot @ LocalSlot::Vacant) => *slot = LocalSlot::Reserved { owner, guarded },
            Some(LocalSlot::Reserved {
                guarded: checked, ..
            }) => *checked |= guarded,
            _ => {}
        }
    }

    pub(crate) fn declaration(&self, id: LocalId, current: TemplateId) -> (TemplateId, bool) {
        match self.ids.get(id as usize) {
            Some(LocalSlot::Reserved { owner, guarded }) => (*owner, *guarded),
            _ => (current, false),
        }
    }

    pub(crate) fn row(&self, id: LocalId) -> Option<&LocalInfo<'h>> {
        Some(&self.rows[self.index(id)?])
    }
    pub(crate) fn tuple_position(&self, index: &Expr) -> Option<usize> {
        let position = match runtime(index) {
            Some(("arrayRecordIndex", [_, position])) => position,
            _ => index,
        };
        let literal = match position {
            Expr::LocalGet(id) if self.row(*id)?.flags.contains(LocalFlags::GENERATED) => {
                self.stable_value(*id)?
            }
            _ => position,
        };
        perry_input::hir_compat::literal_index(literal).map(|i| i as usize)
    }

    pub(super) fn scaled(&self, expr: &Expr) -> bool {
        match expr {
            Expr::LocalGet(id) => self
                .row(*id)
                .is_some_and(|local| local.flags.contains(LocalFlags::SCALED)),
            Expr::Binary { left, right, .. } | Expr::MathPow(left, right) => {
                self.scaled(left) || self.scaled(right)
            }
            Expr::NumberCoerce(value) => self.scaled(value),
            _ => false,
        }
    }

    pub(in crate::engine) fn stable_value(&self, id: LocalId) -> Option<&'h Expr> {
        let local = self.row(id)?;
        local.initializer.filter(|_| !local.reassigned())
    }

    pub(crate) fn insert(&mut self, row: LocalInfo<'h>) -> LocalIdx {
        let id = row.id as usize;
        let index = self.rows.push(row);
        self.reserve_ids(id);
        match self.ids.get_mut(id) {
            Some(slot) => *slot = LocalSlot::Bound(index),
            None => self.ids.push(LocalSlot::Bound(index)),
        }
        index
    }

    pub(crate) fn index_definition(&mut self, stmt: &'h Stmt, classes: &mut ClassCaptures<'h>) {
        let Some((id, init)) = definition(stmt) else {
            return;
        };
        let Some(local) = self.index(id) else { return };
        classes.alias(id, init);
        let binding = match runtime(init) {
            Some(("arrayRecordNeedsIterator", [])) => Binding::Guard,
            Some(("arrayRecordNeedsIterator", [Expr::LocalSet(local, source), ..])) if matches!(&**source, Expr::LocalGet(other) if other == local) => {
                Binding::Guard
            }
            Some(("arrayRecordPayload", _)) => Binding::Temporary,
            _ if let Expr::Conditional { then_expr, .. } = init
                && let Some(("arrayRecordLiteral", values)) = runtime(then_expr) =>
            {
                for value in values {
                    if let Expr::LocalGet(id) = value
                        && let Some(value) = self.index(*id)
                    {
                        self.rows[value].role = Some(Binding::Temporary);
                    }
                }
                Binding::Expanded
            }
            _ if self.rows[local].flags.contains(LocalFlags::GENERATED)
                && self.dense_branch(init).is_some() =>
            {
                Binding::Temporary
            }
            _ => return,
        };
        self.rows[local].role = Some(binding);
    }

    pub(crate) fn binding(&self, id: LocalId) -> Option<Binding> {
        self.row(id)?.role
    }

    pub(crate) fn checked_class_capture(
        &self,
        id: LocalId,
    ) -> Option<crate::engine::types::NameId> {
        if let Some(Binding::ClassCell(name)) = self.binding(id) {
            return Some(name);
        }
        self.row(id)?.cell_guard()
    }

    /// HIR represents a mutable class capture with a synthetic one-element array.
    /// Its generated store is PutValue on the binding, so the TDZ check follows the RHS.
    pub(crate) fn checked_class_write<'a>(
        &self,
        reference: Reference<'a>,
    ) -> Option<(LocalId, &'a Expr)> {
        let Reference {
            object: Expr::LocalGet(id),
            key: MemberKey::Computed(Expr::Integer(0), 0),
            access: Access::Assign(value),
        } = reference
        else {
            return None;
        };
        self.checked_class_capture(*id).map(|_| (*id, value))
    }

    pub(crate) fn iterator_result<'a>(&self, stmts: &'a [Stmt]) -> Option<(&'a Expr, bool)> {
        let [Stmt::Expr(Expr::LocalSet(id, kind)), result, ..] = stmts else {
            return None;
        };
        if !matches!(self.binding(*id), Some(Binding::Step)) {
            return None;
        }
        let done = match kind.as_ref() {
            Expr::Number(0.0) => false,
            Expr::Number(1.0) => true,
            _ => return None,
        };
        let value = match result {
            Stmt::Return(Some(value), _) => value,
            // A private frame saves the result across its redundant brand pop.
            Stmt::If {
                condition: Expr::Bool(true),
                then_branch,
                else_branch: None,
            } if let [
                Stmt::Let {
                    id,
                    init: Some(value),
                    ..
                },
                Stmt::Expr(Expr::PrivateLexicalBrandPop),
                Stmt::Return(Some(Expr::LocalGet(result)), _),
            ] = then_branch.as_slice()
                && id == result =>
            {
                value
            }
            _ => return None,
        };
        Some((value, done))
    }

    fn dense_test(&self, expr: &Expr) -> Option<bool> {
        match expr {
            Expr::ArrayIterationPatched => Some(false),
            Expr::LocalGet(id) => {
                matches!(self.binding(*id), Some(Binding::Guard)).then_some(false)
            }
            Expr::Unary {
                op: perry_hir::UnaryOp::Not,
                operand,
            } => Some(!self.dense_test(operand)?),
            _ if let Some((left, value)) = compared_bool(expr) => {
                Some(self.dense_test(left)? == value)
            }
            _ if matches!(
                runtime(expr),
                Some(("arrayRecordNeedsIterator", [Expr::LocalGet(_), ..]))
            ) =>
            {
                Some(false)
            }
            _ => None,
        }
    }

    pub(crate) fn normalized_statements<'a>(&self, stmt: &'a Stmt) -> Option<&'a [Stmt]> {
        match stmt {
            Stmt::Let { id, .. } | Stmt::Expr(Expr::LocalSet(id, _))
                if matches!(self.binding(*id), Some(Binding::Guard | Binding::Step)) =>
            {
                Some(&[])
            }
            // The builtin array iterator has no observable close operation.
            Stmt::Try {
                forof_completion: Some(_),
                body,
                ..
            } => Some(body),
            Stmt::If {
                condition,
                then_branch,
                else_branch,
            } => Some(if self.dense_test(condition)? {
                then_branch
            } else {
                else_branch.as_deref().unwrap_or_default()
            }),
            _ => None,
        }
    }

    fn dense_branch<'a>(&self, expr: &'a Expr) -> Option<&'a Expr> {
        let Expr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } = expr
        else {
            return None;
        };
        if let Some(test) = self.dense_test(condition) {
            return Some(if test { then_expr } else { else_expr });
        }
        let Expr::LocalGet(id) = &**else_expr else {
            return None;
        };
        let available = self.bound_element(*id)?.available;
        (matches!(available, Availability::Known(false))
            && crate::narrowing::tests_undefined(condition, *id))
        .then_some(then_expr)
    }

    pub(crate) fn expression<'a>(&self, expr: &'a Expr) -> Option<RecordExpr<'a>> {
        if let Some(value) = self.dense_branch(expr) {
            return Some(RecordExpr::Value(value));
        }
        Some(match runtime(expr)? {
            ("arrayRecordForBound" | "arrayRecordForUpdate", [guard, value, ..])
            | ("arrayRecordForValue", [guard, _, value])
                if self.dense_test(guard) == Some(false) =>
            {
                self.expression(value).unwrap_or(RecordExpr::Value(value))
            }
            ("arrayRecordIndex", [value] | [value, Expr::Integer(_)]) => RecordExpr::Value(value),
            ("requireObjectCoercible", [value, ..]) => RecordExpr::RequireObject(value),
            ("arrayRecordLength", [source]) => RecordExpr::Length(source),
            ("iteratorRestAppend", [array, value]) => RecordExpr::RestAppend(array, value),
            ("arrayRecordPayload", [Expr::LocalGet(source), Expr::LocalSet(id, value), _]) => {
                if matches!(self.binding(*source), Some(Binding::Expanded)) {
                    RecordExpr::Value(value)
                } else {
                    RecordExpr::Payload(*id, value)
                }
            }
            ("arrayRecordClose", [source, _, done, _, Expr::Bool(abrupt)]) => RecordExpr::Close {
                source,
                done,
                abrupt: *abrupt,
            },
            _ => return None,
        })
    }

    pub(crate) fn is_release(&self, expr: &Expr) -> bool {
        let Expr::LocalSet(id, value) = expr else {
            return false;
        };
        self.binding(*id).is_some() && matches!(**value, Expr::Undefined)
    }

    pub(crate) fn initializer<'a>(&self, id: LocalId, init: Option<&'a Expr>) -> Option<&'a Expr> {
        match (self.binding(id), init) {
            (Some(Binding::YieldedValue), Some(Expr::Undefined)) => None,
            (_, init) => init,
        }
    }

    pub(crate) fn index_iterator_value(&mut self, expr: &Expr) {
        let id = match runtime(expr) {
            Some(("iteratorRestAppend", [_, Expr::LocalGet(id)]))
            | Some(("arrayRecordForValue", [_, Expr::LocalGet(id), _])) => *id,
            _ => return,
        };
        if let Some(local) = self.index(id)
            && self.rows[local].flags.contains(LocalFlags::GENERATED)
        {
            // Initialization and release write undefined outside the yielded value's lifetime.
            self.rows[local].role = Some(Binding::YieldedValue);
        }
    }

    pub(crate) fn index_elements(&mut self, statements: &'h [Stmt]) {
        for [previous, statement] in statements.array_windows() {
            if let Some(element) = self.recognize_element(statement)
                && matches!(definition(previous), Some((id, Expr::Undefined)) if id == element.id)
                && let Some(local) = self.index(element.id)
            {
                self.rows[local].initializer = Some(element.value);
                self.rows[local].element = Some(self.elements.len());
                self.elements.push(element);
            }
        }
    }

    pub(crate) fn element<'a>(&self, statements: &'a [Stmt]) -> Option<(Element<'h>, &'a [Stmt])> {
        let [previous, Stmt::If { condition, .. }, rest @ ..] = statements else {
            return None;
        };
        let (id, _) = definition(previous)?;
        let element = self.bound_element(id)?;
        std::ptr::eq(condition, element.condition).then_some((*element, rest))
    }

    fn bound_element(&self, id: LocalId) -> Option<&Element<'h>> {
        self.elements.get(self.row(id)?.element?)
    }

    fn recognize_element(&self, stmt: &'h Stmt) -> Option<Element<'h>> {
        let Stmt::If {
            condition,
            then_branch,
            else_branch: Some(pull),
        } = stmt
        else {
            return None;
        };
        let (Expr::LocalGet(done), true) = compared_bool(condition)? else {
            return None;
        };
        let [Stmt::Expr(Expr::LocalSet(id, missing))] = then_branch.as_slice() else {
            return None;
        };
        if !matches!(&**missing, Expr::Undefined) {
            return None;
        }
        let indexed = pull
            .iter()
            .filter_map(definition)
            .find_map(|(_, value)| self.dense_branch(value))?;
        let (success, test) = match indexed {
            Expr::Conditional {
                condition,
                then_expr,
                ..
            } => (&**then_expr, Some(&**condition)),
            other => (other, None),
        };
        let Expr::Sequence(steps) = success else {
            return None;
        };
        let [Expr::LocalSet(target, value), remaining @ ..] = steps.as_slice() else {
            return None;
        };
        if target != id {
            return None;
        }
        let advance = remaining
            .first()
            .filter(|expr| !matches!(expr, Expr::Bool(_)));
        let available = match test {
            Some(test) => Availability::Test(test),
            None => Availability::Known(matches!(steps.last(), Some(Expr::Bool(false)))),
        };
        Some(Element {
            id: *id,
            value,
            advance,
            done: *done,
            condition,
            available,
        })
    }
}

/// HIR gives each class member a fresh parameter or prologue local for
/// the same capture. Connect these by the environment slot, independent of
/// whether the definition or its method bodies were indexed first.
#[derive(Default)]
pub(crate) struct ClassCaptures<'h> {
    inputs: rustc_hash::FxHashMap<&'h str, &'h [Expr]>,
    aliases: Vec<(LocalId, &'h str, u32)>,
}

impl<'h> ClassCaptures<'h> {
    pub(crate) fn register(&mut self, expr: &'h Expr) {
        if let Expr::RegisterClassCaptures {
            class_name,
            captures,
        }
        | Expr::ClassExprFresh {
            template: class_name,
            captured_args: captures,
            ..
        } = expr
        {
            self.inputs.insert(class_name, captures);
        }
    }

    fn alias(&mut self, id: LocalId, value: &'h Expr) {
        if let Expr::ClassEnvGet {
            class_name, index, ..
        }
        | Expr::ClassCaptureValue {
            class_name, index, ..
        } = value
        {
            self.aliases.push((id, class_name, *index));
        }
    }

    pub(crate) fn bind(mut self, locals: &mut Locals<'_>) {
        loop {
            let count = self.aliases.len();
            self.aliases.retain(|&(alias, name, slot)| {
                let Some(Expr::LocalGet(id)) = self
                    .inputs
                    .get(name)
                    .and_then(|values| values.get(slot as usize))
                else {
                    return false;
                };
                let Some(name) = locals.checked_class_capture(*id) else {
                    return true;
                };
                if let Some(local) = locals.index(alias) {
                    locals[local].role = Some(Binding::ClassCell(name));
                }
                false
            });
            if count == self.aliases.len() {
                break;
            }
        }
    }
}
