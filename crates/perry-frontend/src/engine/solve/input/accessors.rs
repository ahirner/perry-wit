use super::super::arithmetic::Resolution;
use super::*;
use perry_input::{Access, MemberKey, Routine};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Operation {
    Read,
    Assign,
    ReflectGet,
    ReflectSet,
}

#[derive(Default)]
pub(super) struct Accessors<'h> {
    keys: std::collections::HashSet<&'h str>,
    elements: bool,
    any: bool,
    helpers: HashMap<Operation, TemplateId>,
    list: Option<TemplateId>,
}

impl<'h> Accessors<'h> {
    pub(super) fn new(
        hir: &'h super::super::Bodies,
        literals: &perry_input::LiteralShapes<'h>,
    ) -> Self {
        let mut keys = Self::default();
        hir.source_expressions(|e| {
            if let Expr::ObjectDefineProperty(_, key, descriptor) = e {
                if let Expr::New {
                    class_name, args, ..
                } = &**descriptor
                    && let Some(fields) = literals.fields(class_name, args.len())
                    && fields
                        .iter()
                        .all(|f| !matches!(f.name.as_str(), "get" | "set"))
                {
                    return;
                }
                match &**key {
                    Expr::String(s) if perry_mir::array_index(s.as_bytes()).is_some() => {
                        keys.elements = true
                    }
                    Expr::String(s) => {
                        keys.keys.insert(s);
                    }
                    Expr::Number(_) | Expr::Integer(_) => keys.elements = true,
                    _ => keys.any = true,
                }
            }
        });
        keys
    }
    pub(super) fn observes(&self, key: &MemberKey<'_, Register>) -> bool {
        self.any
            || match key {
                MemberKey::Named(n, _) => {
                    self.keys.contains(n)
                        || self.elements && perry_mir::array_index(n.as_bytes()).is_some()
                }
                MemberKey::Computed(..) => self.elements || !self.keys.is_empty(),
            }
    }
}

impl Input<'_, '_> {
    pub(super) fn accessor(
        &mut self,
        target: Register,
        key: Register,
        action: Access<'_, Register>,
    ) -> Result<Register> {
        use Operation::*;
        let (operation, arguments) = match action {
            Access::Read => (Read, vec![target, key]),
            Access::Assign(x) => (Assign, vec![target, key, x]),
            Access::ReflectGet(r) => (ReflectGet, vec![target, key, r.unwrap_or(target)]),
            Access::ReflectSet(x, r) => (ReflectSet, vec![target, key, x, r.unwrap_or(target)]),
            Access::Update { op, prefix, .. } => {
                let prior = self.accessor(target, key, Access::Read)?;
                use perry_hir::ir::{BinaryOp, UpdateOp};
                let step = if matches!(op, BinaryOp::Add) {
                    UpdateOp::Increment
                } else {
                    UpdateOp::Decrement
                };
                let (before, after) = self.body.advance(prior, step);
                self.accessor(target, key, Access::Assign(after))?;
                return Ok(if prefix { after } else { before });
            }
            Access::Has | Access::Delete => {
                return Err(Diagnostic::internal(
                    "descriptor inspection is not an accessor call",
                ));
            }
        };
        let callee = self.accessor_helper(operation);
        let result = self
            .body
            .call(Callee::Direct(callee), arguments, None, self.handler);
        Ok(if let Access::Assign(x) = action {
            x
        } else {
            result
        })
    }

    fn accessor_helper(&mut self, operation: Operation) -> TemplateId {
        use Operation::*;
        if let Some(&id) = self.index.accessors.helpers.get(&operation) {
            return id;
        }
        let (count, receiver, mode) = match operation {
            Read => (2, 0, Resolution::Read(0, 1)),
            ReflectGet => (3, 2, Resolution::Read(0, 1)),
            Assign => (3, 0, Resolution::Write(0, 1, 2, None)),
            ReflectSet => (4, 3, Resolution::Write(0, 1, 2, Some(3))),
        };
        let mut lookup = Summary {
            arity: count,
            requests: vec![Ty::OPEN; count as usize],
            ..Default::default()
        };
        let (raw, callback) = lookup.resolve(self.types, mode);
        let argc = count + 2;
        let mut make = |may_call: bool| {
            let mut arm = Summary {
                arity: argc,
                requests: vec![Ty::OPEN; argc as usize],
                ..Default::default()
            };
            if may_call {
                arm.boundary(Branch::If(0));
                let arguments = if matches!(operation, Assign | ReflectSet) {
                    vec![0, 4]
                } else {
                    vec![0]
                };
                let called = arm.callback(Some(2 + receiver), arguments, None, None);
                let result = match operation {
                    ReflectSet => {
                        arm.constant(self.types.boolean_literal(true), Provenance::Scalar)
                    }
                    Assign => 4,
                    Read | ReflectGet => called,
                };
                arm.effects.push(Effect::Copy(result, Place::Result));
                arm.boundary(Branch::Else);
            }
            let data = match operation {
                Assign => 4,
                ReflectSet => arm.compute(Expression::Run(Routine::Boolean, 1, None, None)),
                Read | ReflectGet => arm.compute(Expression::Property(Resolution::Data(1, 2, 3))),
            };
            arm.effects.push(Effect::Copy(data, Place::Result));
            if may_call {
                arm.boundary(Branch::End);
            }
            self.index.prepare("<property>", arm)
        };
        let target = Callee::Override {
            expected: None,
            inherited: make(false),
            shadowed: make(true),
        };
        let args = [callback, raw].into_iter().chain(0..count).collect();
        let result = lookup.call(target, args, None, None);
        let id = self.index.prepared_method(lookup, result);
        self.index.accessors.helpers.insert(operation, id);
        id
    }
}

pub(in super::super) fn list_observer(
    index: &mut ModuleIndex<'_>,
    ctx: &Context,
    types: &mut TypeTable,
    ty: Ty,
) -> Result<Option<TemplateId>> {
    use crate::engine::types::Aggregate;
    use perry_mir::site::Sequence;
    if !matches!(types.kind(ty), TyKind::Fixed(Aggregate::Array(_)))
        || !(index.accessors.any || index.accessors.elements)
    {
        return Ok(None);
    }
    if index.accessors.list.is_some() {
        return Ok(index.accessors.list);
    }
    let mut input = Input::new(ctx, types, index);
    input.signature(1, false);
    let source = 0;
    let valid = input
        .body
        .compute(Expression::Run(Routine::ArrayIsArray, source, None, None));
    input.body.boundary(Branch::If(valid));
    let out = input.body.fresh(input.types.list_literal());
    let length = input.length(source);
    let zero = input.literal(&Expr::Integer(0))?;
    let cursor = input.body.register();
    input
        .body
        .effects
        .push(Effect::Copy(zero, Place::Local(cursor)));
    input.body.boundary(Branch::Loop(None));
    let test = input.body.compute(Expression::Compare(
        perry_hir::ir::CompareOp::Lt,
        cursor,
        length,
    ));
    input.body.boundary(Branch::Test(test));
    let value = input.accessor(source, cursor, Access::Read)?;
    input
        .body
        .sequence(out, Property::Element, Sequence::Append, value);
    input.body.boundary(Branch::Advance(None));
    input
        .body
        .update(cursor, perry_hir::ir::UpdateOp::Increment);
    input.body.boundary(Branch::End);
    input.body.effects.push(Effect::Copy(out, Place::Result));
    input.body.boundary(Branch::Else);
    input.body.effects.push(Effect::Copy(source, Place::Result));
    input.body.boundary(Branch::End);
    let body = input.finish();
    let id = index.prepare("<list observation>", body);
    index.accessors.list = Some(id);
    Ok(Some(id))
}
