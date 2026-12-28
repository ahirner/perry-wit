use super::body::Effect;
use super::{
    HashMap, Idx, LocalId, TemplateId, Ty, TypeTable, Value,
    body::{Call, Summary},
    member::{Key, Member, Port},
    property::{Part, Property, Provenance},
};
use crate::engine::relation::{Place, Register};
use perry_hir::ir::{ArrayElement, BinaryOp, CallArg, Expr, Stmt};
use perry_wit_diagnostics::{Diagnostic, Result};
use pliron::context::Context;

use perry_hir::{ir::Param, types::FuncId};

pub(super) struct ModuleIndex<'h> {
    literals: perry_input::LiteralShapes<'h>,
    functions: HashMap<FuncId, (&'h perry_hir::ir::Function, Option<TemplateId>)>,
    bodies: Vec<Definition<'h>>,
    pub(super) capture_free: Vec<bool>,
}

#[derive(Clone, Copy)]
pub(super) struct Definition<'h> {
    #[cfg(test)]
    pub(super) name: &'h str,
    params: &'h [Param],
    pub(super) body: &'h [Stmt],
}

impl<'h> ModuleIndex<'h> {
    pub(super) fn new(hir: &'h super::Bodies) -> Self {
        let init = Definition {
            #[cfg(test)]
            name: "<init>",
            params: &[],
            body: &hir.init,
        };
        Self {
            bodies: vec![init],
            capture_free: vec![true],
            functions: hir.functions.iter().map(|f| (f.id, (f, None))).collect(),
            literals: perry_input::LiteralShapes::new(&hir.classes),
        }
    }

    pub(super) fn template_of_func(&mut self, id: FuncId) -> Option<TemplateId> {
        let (f, slot) = self.functions.get_mut(&id)?;
        Some(*slot.get_or_insert_with(|| {
            let id = TemplateId(u32::try_from(self.bodies.len()).expect("template limit"));
            self.capture_free.push(f.captures.is_empty());
            self.bodies.push(Definition {
                #[cfg(test)]
                name: &f.name,
                params: &f.params,
                body: &f.body,
            });
            id
        }))
    }

    pub(super) fn pending(&self, compiled: usize) -> Option<Definition<'h>> {
        self.bodies.get(compiled).copied()
    }

    #[cfg(test)]
    pub(super) fn view(&self, id: TemplateId) -> &Definition<'h> {
        &self.bodies[id.index()]
    }
}

struct Input<'a, 'h> {
    ctx: &'a Context,
    types: &'a mut TypeTable,
    index: &'a mut ModuleIndex<'h>,
    body: Summary,
}

pub(super) fn summarize(
    ctx: &Context,
    types: &mut TypeTable,
    index: &mut ModuleIndex<'_>,
    view: Definition<'_>,
) -> Result<Summary> {
    let mut body = Summary::default();
    for p in view.params.iter().filter(|p| p.arguments_object.is_none()) {
        let at = body.local(p.id);
        if p.is_rest {
            let items = body.register();
            body.rest = Some(items);
            body.effects
                .push(Effect::Allocate(at, types.array(Ty::BOTTOM)));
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
        input.body.effects.push(Effect::Copy(result, Place::Result));
    }
    Ok(input.body)
}

impl Summary {
    fn local(&mut self, id: LocalId) -> Register {
        if let Some(&r) = self.locals.get(&id) {
            return r;
        }
        let r = self.register();
        self.locals.insert(id, r);
        r
    }

    fn fresh(&mut self, ty: Ty) -> Register {
        let id = self.register();
        self.effects.push(Effect::Allocate(id, ty));
        id
    }

    fn member(&mut self, object: Register, key: Key<Register>, port: Port<Register>) {
        self.effects.push(Effect::Access(Member {
            base: object,
            receiver: object,
            part: Part::Data,
            key,
            port,
        }));
    }

    fn constant(&mut self, ty: Ty, origin: Provenance) -> Register {
        let id = self.register();
        self.effects.push(Effect::Literal(id, Value { ty, origin }));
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
                    self.body
                        .effects
                        .push(Effect::Copy(value, Place::Local(slot)));
                }
                Stmt::Expr(e) => {
                    self.expr(e)?;
                }
                Stmt::Return(value, _) => {
                    let source = self.optional(value.as_ref())?;
                    self.body.effects.push(Effect::Copy(source, Place::Result));
                    return Ok(true);
                }
                Stmt::Throw(value) => {
                    let source = self.expr(value)?;
                    self.body
                        .effects
                        .push(Effect::Copy(source, Place::Exception));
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
        let reg = if let Some(projection) = super::projection::prepare(e) {
            let mut values = [None; 4];
            for (slot, input) in values.iter_mut().zip(projection.inputs) {
                if let Some(operand) = input {
                    *slot = Some(self.expr(operand)?);
                }
            }
            self.body
                .project(projection, values, self.types)
                .ok_or_else(|| Diagnostic::internal("incomplete member operands"))?
        } else {
            self.operand(e)?
        };
        self.body.sites.push(reg);
        Ok(reg)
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
                self.body.effects.push(Effect::Copy(at, Place::Local(tail)));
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

    fn object<'a>(
        &mut self,
        fields: impl Iterator<Item = (&'a str, &'a Expr)>,
    ) -> Result<Register> {
        let obj = self.body.fresh(self.types.object(&[], None));
        for (name, value) in fields {
            let key = Property::Field(self.types.intern_name(name));
            let src = self.expr(value)?;
            self.body.member(obj, Key::Fixed(key), Port::Write(src));
        }
        Ok(obj)
    }

    fn operand(&mut self, e: &Expr) -> Result<Register> {
        let ty = match e {
            Expr::LocalGet(id) => return Ok(self.body.local(*id)),
            Expr::LocalSet(id, value) => {
                let dst = self.body.local(*id);
                let src = self.expr(value)?;
                self.body.effects.push(Effect::Copy(src, Place::Local(dst)));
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
                return self.object(entries.iter().map(|(n, e)| (n.as_str(), e)));
            }
            Expr::New {
                class_name,
                args,
                cap_args_appended: 0,
                ..
            } => {
                if let Some(fields) = self.index.literals.fields(class_name, args.len()) {
                    return self.object(fields.iter().zip(args).map(|(f, e)| (f.name.as_str(), e)));
                }
                unimplemented!("project a constructor call")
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
                self.body.effects.extend([
                    Effect::Copy(a, Place::Local(slot)),
                    Effect::Copy(b, Place::Local(slot)),
                ]);
                return Ok(slot);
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
