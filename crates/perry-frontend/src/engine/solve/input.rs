use super::{
    HashMap, LocalId, TemplateId, Ty, TypeTable, Value,
    member::Member,
    property::{Part, Property, Provenance},
};
use crate::engine::{
    relation::{Action, Register},
    types::{IdxVec, NameId},
};
use perry_hir::ir::{BinaryOp, Expr, Stmt};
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

enum Key {
    Fixed(NameId),
    Computed(Register),
}

pub(super) struct Call {
    pub(super) callee: TemplateId,
    pub(super) arguments: Vec<Register>,
    pub(super) result: Register,
}

#[derive(Default)]
pub(super) struct Summary {
    pub(super) size: usize,
    pub(super) parameters: Vec<Register>,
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
            body.parameters.push(at);
        }
        let statements = view.body;
        let mut input = Input {
            ctx,
            types,
            index,
            body,
        };
        if !input.block(statements)? {
            let result = input.body.constant(Ty::VOID, Provenance::EMPTY);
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
            None => Ok(self.body.constant(Ty::VOID, Provenance::EMPTY)),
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
            MemberKey::Named(n, _) => Key::Fixed(self.types.intern_name(n)),
            MemberKey::Computed(index, _) => Key::Computed(self.expr(index)?),
        };
        let result = match r.access {
            Access::Read => self.body.register(),
            Access::Assign(value) => self.expr(value)?,
            _ => unimplemented!("project descriptor updates and deletions"),
        };
        self.body.members.push(match (key, r.access) {
            (Key::Fixed(property), Access::Read) => Member::PropertyGet {
                object,
                property,
                result,
            },
            (Key::Computed(index), Access::Read) => Member::IndexGet {
                object,
                index,
                result,
            },
            (Key::Fixed(name), _) => Member::Define {
                object,
                part: Part::Data,
                key: Property::Field(name),
                value: result,
            },
            (Key::Computed(key), _) => Member::PutValueSet {
                target: object,
                receiver: object,
                key,
                value: result,
            },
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
            Expr::Call { callee, args, .. } => {
                let Expr::FuncRef(id) = &**callee else {
                    unimplemented!("resolve indirect call targets")
                };
                let callee = self
                    .index
                    .template_of_func(*id)
                    .ok_or_else(|| Diagnostic::internal("missing call template"))?;
                let arguments = args
                    .iter()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<_>>()?;
                let result = self.body.register();
                self.body.calls.push(Call {
                    callee,
                    arguments,
                    result,
                });
                return Ok(result);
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
                self.body.members.push(Member::PutValueSet {
                    target,
                    key,
                    value,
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
        Ok(self.body.constant(ty, Provenance::EMPTY))
    }
}
