use super::body::{Branch, Effect};
use super::{
    HashMap, LocalId, LocalIdx, Ty,
    bindings::{Binding, Event, Observer},
    body::{Address, Link, Summary},
};
use crate::engine::relation::Place;
use crate::engine::relation::Register;
use perry_hir::ir::{Expr, Stmt};
use perry_input::{Binding as Kind, LocalDeclaration};
use perry_mir::{capture::Scope, site::Extent};
use std::collections::hash_map::Entry;

pub(super) fn begin_loop(
    body: &mut Summary,
    src: &[Option<LocalDeclaration>],
    init: Option<&Stmt>,
    vars: &mut HashMap<LocalId, Local>,
    head: Option<Register>,
) {
    if let Some(Stmt::Let {
        id, init: Some(_), ..
    }) = init
    {
        if matches!(declaration(src, *id), Some(Kind::Element)) {
            if let Entry::Occupied(slot) = vars.entry(*id) {
                let local = slot.into_mut();
                local.binding.slot = body.iterate(local.binding.slot, Extent::Live);
                body.block = body.effects.len();
                local.version = None;
                return;
            }
        }
    }
    body.boundary(Branch::Loop(head));
}

pub(super) struct Local {
    pub(super) binding: Binding,
    pub(super) imported: bool,
    pub(super) width: Option<perry_contract::types::Integer>,
    pub(super) version: Option<(usize, usize, Register)>,
}

fn declaration(src: &[Option<LocalDeclaration>], id: LocalId) -> Option<Kind> {
    match src.get(id as usize) {
        Some(Some(d)) => d.kind,
        _ => None,
    }
}

impl Local {
    pub(super) fn counter(
        &self,
        head: Register,
        prior: &perry_hir::ir::Stmt,
        test: &Expr,
        step: &Expr,
    ) -> bool {
        use perry_hir::ir::{CompareOp, Stmt, UpdateOp};
        let Stmt::Let {
            id,
            init: Some(Expr::Integer(n)),
            lexical: true,
            ..
        } = prior
        else {
            return false;
        };
        let Expr::Compare {
            op: CompareOp::Lt,
            left,
            ..
        } = test
        else {
            return false;
        };
        self.binding.slot == head
            && self.width.is_none()
            && matches!(self.binding.scope,Scope::Iteration(i) if i==head)
            && *n >= 0
            && *n < u32::MAX as i64
            && matches!(**left,Expr::LocalGet(i) if i==*id)
            && matches!(step,Expr::Update{id:i,op:UpdateOp::Increment,..} if i==id)
    }

    pub(super) fn seal(&self, body: &mut Summary, at: usize, limit: super::arithmetic::Limit) {
        let v = &self.binding;
        if v.uses.writes || !v.observers.is_empty() || at >= body.effects.len() {
            return;
        }
        if let Effect::Copy(src, Place::Local(dst)) = body.effects[at] {
            if src == v.slot {
                body.effects[at] =
                    Effect::Compute(super::arithmetic::Expression::Counter(src, limit), dst);
            }
        }
    }

    pub(super) fn finish(self, body: &mut Summary, src: &[Option<LocalDeclaration>], id: LocalId) {
        #[cfg(test)]
        body.locals.insert(id, self.binding.slot);
        if matches!(declaration(src, id), Some(Kind::Module)) {
            let b = &self.binding;
            body.links.push(Link {
                address: Address::Module(id),
                local: b.slot,
                read: b.uses.reads || b.uses.passes,
                write: b.uses.writes || (b.initialized && !self.imported),
            });
        }
        if !self.binding.observers.is_empty() {
            body.bindings.push(self.binding);
        }
    }

    pub(super) fn resolve<'a>(
        vars: &'a mut HashMap<LocalId, Local>,
        body: &mut Summary,
        id: LocalId,
    ) -> &'a mut Local {
        match vars.entry(id) {
            Entry::Occupied(slot) => slot.into_mut(),
            Entry::Vacant(slot) => slot.insert(Self {
                binding: Binding::new(body.register()),
                imported: false,
                width: None,
                version: None,
            }),
        }
    }

    pub(super) fn store(&mut self, body: &mut Summary, value: Register) {
        body.effects
            .push(Effect::Copy(value, Place::Local(self.binding.slot)));
        self.version = Some((body.block, body.calls.len(), value));
    }

    pub(super) fn declare(
        &mut self,
        src: &[Option<LocalDeclaration>],
        id: LocalId,
        head: &mut Option<Register>,
        lexical: bool,
        nested: bool,
    ) -> Register {
        let slot = self.binding.slot;
        self.binding.scope = match declaration(src, id) {
            Some(Kind::PerIteration) => Scope::Iteration(*head.get_or_insert(slot)),
            Some(Kind::Element) => Scope::Block,
            None if nested && lexical => Scope::Block,
            Some(Kind::Module) | None => Scope::Activation,
        };
        slot
    }
}

pub(super) fn project_local(
    vars: &mut HashMap<LocalId, Local>,
    body: &mut Summary,
    src: &[Option<LocalDeclaration>],
    e: &Expr,
    rhs: Option<Register>,
    head: Option<Register>,
) -> Option<Register> {
    let (id, access) = match e {
        Expr::LocalGet(id) => (*id, Event::Read),
        Expr::LocalSet(id, _) => (*id, Event::Assign),
        Expr::Update { id, .. } => (*id, Event::Update(head)),
        _ => return None,
    };
    let local = Local::resolve(vars, body, id);
    let at = local.binding.record(access);
    match e {
        Expr::LocalSet(..) => {
            let value = rhs.expect("assignment operand");
            local.store(body, value);
            Some(value)
        }
        Expr::Update { op, prefix, .. } => {
            let (before, after) = body.update(at, *op);
            local.version = Some((body.block, body.calls.len(), after));
            Some(if *prefix { after } else { before })
        }
        _ => {
            match local.version {
                Some((block, call, value))
                    if !local.imported
                        && local.binding.observers.is_empty()
                        && (!matches!(declaration(src, id), Some(Kind::Module))
                            || call == body.calls.len())
                        && block == body.block
                        && value != at =>
                {
                    return Some(value);
                }
                _ => {}
            }
            let copy = body.register();
            body.effects.push(Effect::Copy(at, Place::Local(copy)));
            local.version = Some((body.block, body.calls.len(), copy));
            Some(copy)
        }
    }
}

pub(super) fn enclose(
    owner: &mut Summary,
    locals: &mut HashMap<LocalId, Local>,
    child: &mut Summary,
    nested: &HashMap<LocalId, Local>,
    captures: &[LocalId],
    ty: Ty,
    repeated: bool,
) -> Register {
    let allocation = u32::try_from(owner.effects.len()).expect("effect limit");
    let at = owner.fresh(ty);
    let env = 0;
    for i in 0..captures.len() {
        let id = captures[i];
        let var = &nested.get(&id).expect("declared capture").binding;
        let uses = var.uses;
        child.links.push(Link {
            address: Address::Captured(env, LocalIdx(id)),
            local: var.slot,
            read: uses.reads || uses.passes,
            write: uses.writes,
        });
        let Entry::Occupied(slot) = locals.entry(id) else {
            unreachable!()
        };
        let local = slot.into_mut();
        child.environment.push(super::body::Capture {
            outer: local.binding.slot,
            inner: var.slot,
        });
        owner.links.push(Link {
            address: Address::Enclose(at, LocalIdx(id), local.imported),
            local: local.binding.slot,
            read: uses.writes,
            write: true,
        });
        local.binding.record(if local.imported {
            Event::Forward(uses)
        } else {
            Event::Observe(Observer { allocation, uses }, repeated)
        });
    }
    at
}
