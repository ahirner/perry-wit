use super::{
    HashMap, LocalId, TemplateId, Ty, TypeTable, Value,
    member::{Key, Member, Port},
    property::{Part, Property, Provenance},
};
use crate::engine::{
    relation::{Action, Register},
    types::IdxVec,
};
use perry_hir::ir::{ArrayElement, BinaryOp, CallArg, Expr, Stmt};
use perry_input::{Access, MemberKey, Reference};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;

use perry_hir::{ir::Param, types::FuncId};

pub(super) struct ModuleIndex<'h> {
    functions: HashMap<FuncId, TemplateId>,
    bodies: IdxVec<TemplateId, Definition<'h>>,
}

pub(super) struct Definition<'h> {
    #[cfg(test)]
    pub(super) name: &'h str,
    params: &'h [Param],
    pub(super) body: &'h [Stmt],
}

impl<'h> ModuleIndex<'h> {
    pub(super) fn new(hir: &'h super::Bodies) -> Self {
        let mut bodies = IdxVec::default();
        let mut functions = HashMap::default();
        bodies.push(Definition {
            #[cfg(test)]
            name: "<init>",
            params: &[],
            body: &hir.init,
        });
        for f in &hir.functions {
            let id = bodies.push(Definition {
                #[cfg(test)]
                name: &f.name,
                params: &f.params,
                body: &f.body,
            });
            functions.insert(f.id, id);
        }
        Self { bodies, functions }
    }

    pub(super) fn template_of_func(&self, id: FuncId) -> Option<TemplateId> {
        self.functions.get(&id).copied()
    }

    pub(super) fn view(&self, id: TemplateId) -> &Definition<'h> {
        &self.bodies[id]
    }

    pub(super) fn empty_bodies(&self) -> IdxVec<TemplateId, Option<Summary>> {
        self.bodies.map(|_| None)
    }
}

pub(super) struct Call {
    pub(super) callee: TemplateId,
    pub(super) arguments: Vec<Register>,
    pub(super) spread: Option<Register>,
    pub(super) receiver: Option<Register>,
    pub(super) result: Register,
}

#[derive(Default)]
pub(super) struct Summary {
    pub(super) size: usize,
    pub(super) parameters: Vec<Register>,
    pub(super) rest: Option<Register>,
    pub(super) allocations: Vec<(Register, Ty)>,
    pub(super) locals: HashMap<LocalId, Register>,
    pub(super) sites: Vec<Register>,
    pub(super) constants: Vec<(Register, Value)>,
    pub(super) actions: Vec<Action>,
    pub(super) members: Vec<Member>,
    pub(super) calls: Vec<Call>,
}

struct Input<'a, 'h> {
    ctx: &'a Context,
    types: &'a mut TypeTable,
    index: &'a ModuleIndex<'h>,
    body: Summary,
}

impl Summary {
    pub(super) fn from_hir(
        ctx: &Context,
        types: &mut TypeTable,
        index: &ModuleIndex<'_>,
        template: TemplateId,
    ) -> Result<Self> {
        let view = index.view(template);
        let mut body = Self::default();
        for p in view.params.iter().filter(|p| p.arguments_object.is_none()) {
            let at = body.local(p.id);
            if p.is_rest {
                let items = body.register();
                body.rest = Some(items);
                body.allocations.push((at, types.array(Ty::BOTTOM)));
                body.member(at, Key::Fixed(Property::Element), Port::Write(items));
            } else {
                body.parameters.push(at);
            }
        }
        let statements = view.body;
        let mut input = Input {
            ctx,
            types,
            index,
            body,
        };
        if !input.block(statements)? {
            let result = input.body.constant(Ty::VOID, Provenance::Scalar);
            input.body.actions.push(Action::Return(result));
        }
        Ok(input.body)
    }

    fn register(&mut self) -> Register {
        let id = self.size;
        self.size += 1;
        id
    }

    fn local(&mut self, id: LocalId) -> Register {
        *self.locals.entry(id).or_insert_with(|| {
            self.size += 1;
            self.size - 1
        })
    }

    fn fresh(&mut self, ty: Ty) -> Register {
        let id = self.register();
        self.allocations.push((id, ty));
        id
    }

    fn member(&mut self, object: Register, key: Key<Register>, port: Port<Register>) {
        self.members.push(Member {
            base: object,
            receiver: object,
            part: Part::Data,
            key,
            port,
        });
    }

    fn constant(&mut self, ty: Ty, origin: Provenance) -> Register {
        let id = self.register();
        self.constants.push((id, Value { ty, origin }));
        id
    }
}

impl Input<'_, '_> {
    fn block(&mut self, stmts: &[Stmt]) -> Result<bool> {
        for stmt in stmts {
            match stmt {
                Stmt::Let { id, init, .. } => {
                    let slot = self.body.local(*id);
                    let value = self.optional(init.as_ref())?;
                    self.body.actions.push(Action::Assign(slot, value));
                }
                Stmt::Expr(e) => {
                    self.expr(e)?;
                }
                Stmt::Return(value, _) => {
                    let source = self.optional(value.as_ref())?;
                    self.body.actions.push(Action::Return(source));
                    return Ok(true);
                }
                Stmt::Throw(value) => {
                    let source = self.expr(value)?;
                    self.body.actions.push(Action::Throw(source));
                    return Ok(true);
                }
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    self.expr(condition)?;
                    let a = self.block(then_branch)?;
                    let b = self.block(else_branch.as_deref().unwrap_or_default())?;
                    if a && b {
                        return Ok(true);
                    }
                }
                Stmt::PreallocateBoxes(_)
                | Stmt::PreallocateTdzBoxes(_)
                | Stmt::ReleaseBoxes(_) => {}
                _ => unimplemented!("project HIR control flow into a summary"),
            }
        }
        Ok(false)
    }

    fn optional(&mut self, e: Option<&Expr>) -> Result<Register> {
        match e {
            Some(e) => self.expr(e),
            None => Ok(self.body.constant(Ty::VOID, Provenance::Scalar)),
        }
    }

    fn expr(&mut self, e: &Expr) -> Result<Register> {
        let reg = if let Some(reference) = Reference::of(e) {
            self.reference(reference)?
        } else {
            self.operand(e)?
        };
        self.body.sites.push(reg);
        Ok(reg)
    }

    fn reference(&mut self, r: Reference<'_>) -> Result<Register> {
        let object = self.expr(r.object)?;
        let key = match r.key {
            MemberKey::Named(n, _) => Key::Fixed(Property::Field(self.types.intern_name(n))),
            MemberKey::Computed(index, _) => Key::Computed(self.expr(index)?),
        };
        match r.access {
            Access::Read => Ok(self.read(object, key)),
            Access::Assign(value) => {
                let value = self.expr(value)?;
                self.body.member(object, key, Port::Write(value));
                Ok(value)
            }
            _ => unimplemented!("project descriptor updates and deletions"),
        }
    }

    fn read(&mut self, object: Register, key: Key<Register>) -> Register {
        let out = self.body.register();
        self.body.member(object, key, Port::Read(out));
        out
    }

    fn elements(&mut self, e: &Expr) -> Result<Register> {
        let list = self.expr(e)?;
        Ok(self.read(list, Key::Fixed(Property::Element)))
    }

    fn call<'b>(
        &mut self,
        callee: &Expr,
        args: impl ExactSizeIterator<Item = (&'b Expr, bool)>,
    ) -> Result<Register> {
        let Expr::FuncRef(id) = callee else {
            unimplemented!("resolve indirect call targets")
        };
        let callee = self
            .index
            .template_of_func(*id)
            .ok_or_else(|| Diagnostic::internal("missing call template"))?;
        let mut arguments = Vec::with_capacity(args.len());
        let mut spread = None;
        for (expr, expand) in args {
            let at = if expand {
                self.elements(expr)?
            } else {
                self.expr(expr)?
            };
            if expand || spread.is_some() {
                let tail = *spread.get_or_insert_with(|| self.body.register());
                self.body.actions.push(Action::Assign(tail, at));
            } else {
                arguments.push(at);
            }
        }
        let result = self.body.register();
        self.body.calls.push(Call {
            callee,
            arguments,
            spread,
            receiver: None,
            result,
        });
        Ok(result)
    }

    fn operand(&mut self, e: &Expr) -> Result<Register> {
        let ty = match e {
            Expr::LocalGet(id) => return Ok(self.body.local(*id)),
            Expr::LocalSet(id, value) => {
                let dst = self.body.local(*id);
                let src = self.expr(value)?;
                self.body.actions.push(Action::Assign(dst, src));
                return Ok(src);
            }
            Expr::Call { callee, args, .. } | Expr::RegionCall { callee, args } => {
                return self.call(callee, args.iter().map(|arg| (arg, false)));
            }
            Expr::CallSpread { callee, args, .. } => {
                return self.call(
                    callee,
                    args.iter().map(|arg| match arg {
                        CallArg::Expr(e) => (e, false),
                        CallArg::Spread(e) => (e, true),
                    }),
                );
            }
            Expr::Object(entries) => {
                let obj = self.body.fresh(self.types.object(&[], None));
                for (name, value) in entries {
                    let key = Property::Field(self.types.intern_name(name));
                    let value = self.expr(value)?;
                    self.body.member(obj, Key::Fixed(key), Port::Write(value));
                }
                return Ok(obj);
            }
            Expr::Array(items, _) => {
                let list = self.body.fresh(self.types.array(Ty::BOTTOM));
                for (i, item) in items.iter().enumerate() {
                    let value = self.expr(item)?;
                    self.body
                        .member(list, Key::Fixed(Property::item(i)), Port::Write(value));
                }
                return Ok(list);
            }
            Expr::ArraySpread(items) => {
                let list = self.body.fresh(self.types.array(Ty::BOTTOM));
                let mut fixed = true;
                for (i, item) in items.iter().enumerate() {
                    let value = match item {
                        ArrayElement::Expr(e) => self.expr(e)?,
                        ArrayElement::Hole => self.body.constant(Ty::VOID, Provenance::Scalar),
                        ArrayElement::Spread(e) => {
                            fixed = false;
                            self.elements(e)?
                        }
                    };
                    let key = if fixed {
                        Property::item(i)
                    } else {
                        Property::Element
                    };
                    self.body.member(list, Key::Fixed(key), Port::Write(value));
                }
                return Ok(list);
            }
            Expr::ArrayPush {
                array_id,
                value,
                field_writeback: None,
            }
            | Expr::ArrayPushSpread {
                array_id,
                source: value,
            } => {
                let object = self.body.local(*array_id);
                let value = if matches!(e, Expr::ArrayPushSpread { .. }) {
                    self.elements(value)?
                } else {
                    self.expr(value)?
                };
                self.body
                    .member(object, Key::Fixed(Property::Element), Port::Write(value));
                Ty::NUMBER
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.expr(condition)?;
                let a = self.expr(then_expr)?;
                let b = self.expr(else_expr)?;
                let slot = self.body.register();
                self.body
                    .actions
                    .extend([Action::Assign(slot, a), Action::Assign(slot, b)]);
                return Ok(slot);
            }
            Expr::ReflectSet {
                target,
                key,
                value,
                receiver,
            } => {
                let target = self.expr(target)?;
                let key = self.expr(key)?;
                let value = self.expr(value)?;
                let receiver = match receiver {
                    Some(e) => self.expr(e)?,
                    None => target,
                };
                self.body.members.push(Member {
                    base: target,
                    key: Key::Computed(key),
                    port: Port::Write(value),
                    part: Part::Data,
                    receiver,
                });
                Ty::BOOLEAN
            }
            Expr::Compare { left, right, .. } => {
                self.expr(left)?;
                self.expr(right)?;
                Ty::BOOLEAN
            }
            Expr::Binary {
                op: BinaryOp::Sub,
                left,
                right,
                ..
            } if matches!(**right, Expr::Integer(_) | Expr::Number(_)) => {
                self.expr(left)?;
                self.expr(right)?;
                Ty::NUMBER
            }
            Expr::Undefined => Ty::VOID,
            Expr::Null => Ty::NULL,
            Expr::String(name) => {
                let key = Property::Field(self.types.intern_name(name));
                let ty = self.types.literal(self.ctx, name.as_str());
                return Ok(self.body.constant(ty, Provenance::Key(key)));
            }
            Expr::Integer(n) => {
                let ty = self.types.number_literal(*n as f64);
                if let Ok(index) = u32::try_from(*n)
                    && index != u32::MAX
                {
                    return Ok(self
                        .body
                        .constant(ty, Provenance::Key(Property::Item(index))));
                }
                ty
            }
            Expr::Number(n) => self.types.number_literal(*n),
            Expr::Bool(b) => self.types.boolean_literal(*b),
            Expr::BigInt(_) => Ty::BIGINT,
            _ => unimplemented!("project HIR operand into a summary"),
        };
        Ok(self.body.constant(ty, Provenance::Scalar))
    }
}
