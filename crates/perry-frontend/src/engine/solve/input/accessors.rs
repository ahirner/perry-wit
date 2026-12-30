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
    elements: std::collections::HashSet<u32>,
    any: bool,
    helpers: HashMap<Operation, TemplateId>,
}

pub(super) fn may_define_accessor(
    descriptor: &Expr,
    literals: &perry_input::LiteralShapes<'_>,
) -> bool {
    if let Expr::New {
        class_name, args, ..
    } = descriptor
        && let Some(fields) = literals.fields(class_name, args.len())
    {
        return fields
            .iter()
            .any(|f| matches!(f.name.as_str(), "get" | "set"));
    }
    true
}

impl<'h> Accessors<'h> {
    fn reachable(index: &ModuleIndex<'h>) -> Self {
        use perry_hir::tdz_check::{
            for_each_class_expr, for_each_function_expr, for_each_stmts_expr,
        };
        use std::collections::HashSet;
        #[derive(Clone, Copy, Hash, PartialEq, Eq)]
        enum Root<'a> {
            Init,
            Function(FuncId),
            Class(&'a str),
        }
        let mut roots = vec![Root::Init];
        roots.extend(
            index
                .functions
                .iter()
                .filter_map(|(&id, (_, tag))| tag.map(|_| Root::Function(id))),
        );
        let mut seen = HashSet::new();
        let mut keys = Self::default();
        while let Some(root) = roots.pop() {
            if !seen.insert(root) {
                continue;
            }
            let mut visit = |e: &'h Expr| match e {
                Expr::FuncRef(id) => roots.push(Root::Function(*id)),
                Expr::ClassRef(name)
                | Expr::New {
                    class_name: name, ..
                }
                | Expr::StaticMethodCall {
                    class_name: name, ..
                }
                | Expr::StaticFieldGet {
                    class_name: name, ..
                }
                | Expr::StaticFieldSet {
                    class_name: name, ..
                }
                | Expr::ClassMethodHome {
                    class_name: name, ..
                } => roots.push(Root::Class(name)),
                Expr::ObjectDefineProperty(_, key, d)
                    if may_define_accessor(d, &index.literals) =>
                {
                    if let Some(position) = index_key(key) {
                        keys.elements.insert(position);
                    } else if let Expr::String(s) = &**key {
                        keys.keys.insert(s);
                    } else {
                        keys.any = true;
                    }
                }
                _ => {}
            };
            match root {
                Root::Init => for_each_stmts_expr(&index.source.init, &mut visit),
                Root::Function(id) => {
                    if let Some((f, _)) = index.functions.get(&id) {
                        for_each_function_expr(f, &mut visit);
                    }
                }
                Root::Class(name) => {
                    if let Ok(c) = index.classes.get(name) {
                        for_each_class_expr(c, &mut visit);
                        if let Some(parent) = index.classes.parent(c) {
                            roots.push(Root::Class(&parent.name));
                        }
                    }
                }
            }
        }
        keys
    }
    pub(super) fn observes(&self, key: &MemberKey<'_, Register>, source: Option<&Expr>) -> bool {
        self.any
            || match (key, source) {
                (MemberKey::Named(n, _), _) => {
                    self.keys.contains(n)
                        || perry_mir::array_index(n.as_bytes())
                            .is_some_and(|i| self.elements.contains(&i))
                }
                (_, Some(e)) => {
                    if let Some(i) = index_key(e) {
                        self.elements.contains(&i)
                    } else if let Expr::String(n) = e {
                        self.keys.contains(n.as_str())
                    } else {
                        !self.elements.is_empty() || !self.keys.is_empty()
                    }
                }
                _ => true,
            }
    }
}

fn index_key(e: &Expr) -> Option<u32> {
    match e {
        Expr::String(s) => perry_mir::array_index(s.as_bytes()),
        Expr::Integer(n) => u32::try_from(*n).ok().filter(|&n| n < u32::MAX),
        Expr::Number(n) if *n >= 0.0 && *n < u32::MAX as f64 && n.fract() == 0.0 => Some(*n as u32),
        _ => None,
    }
}

impl Input<'_, '_> {
    fn observe_list(mut self) -> Result<Summary> {
        use perry_mir::site::Sequence;
        self.signature(1, false);
        let source = 0;
        let valid = self
            .body
            .compute(Expression::Run(Routine::ArrayIsArray, source, None, None));
        self.body.boundary(Branch::If(valid));
        let out = self.body.fresh(self.types.list_literal());
        let length = self.length(source);
        let zero = self.literal(&Expr::Integer(0))?;
        let cursor = self.body.register();
        self.body
            .effects
            .push(Effect::Copy(zero, Place::Local(cursor)));
        self.body.boundary(Branch::Loop(None));
        let test = self.body.compute(Expression::Compare(
            perry_hir::ir::CompareOp::Lt,
            cursor,
            length,
        ));
        self.body.boundary(Branch::Test(test));
        let value = self.accessor(source, cursor, Access::Read)?;
        self.body
            .sequence(out, Property::Element, Sequence::Append, value);
        self.body.boundary(Branch::Advance(None));
        self.body.update(cursor, perry_hir::ir::UpdateOp::Increment);
        self.body.boundary(Branch::End);
        self.body.effects.push(Effect::Copy(out, Place::Result));
        self.body.boundary(Branch::Else);
        self.body.effects.push(Effect::Copy(source, Place::Result));
        self.body.boundary(Branch::End);
        Ok(self.finish())
    }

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

pub(in super::super) fn prepare(
    index: &mut ModuleIndex<'_>,
    ctx: &Context,
    types: &mut TypeTable,
    lists: bool,
) -> Result<Option<TemplateId>> {
    index.accessors = Accessors::reachable(index);
    if !lists || !index.accessors.any && index.accessors.elements.is_empty() {
        return Ok(None);
    }
    let body = Input::new(ctx, types, index).observe_list()?;
    let id = index.prepare("<list observation>", body);
    Ok(Some(id))
}
