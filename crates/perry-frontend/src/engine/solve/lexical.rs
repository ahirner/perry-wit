use super::body::{Branch, Effect};
use super::{
    HashMap, LocalId, LocalIdx, Ty,
    bindings::{Binding, Event, Observer},
    body::{Address, Link, Summary},
};
#[cfg(verus_keep_ghost)]
use crate::engine::relation::LOCAL_LIMIT;
use crate::engine::relation::Place;
use crate::engine::relation::Register;
use perry_hir::ir::{Expr, Stmt};
use perry_input::{Binding as Kind, LocalDeclaration};
use perry_mir::{
    capture::Scope,
    site::{Extent, Sequence},
};
use std::collections::hash_map::Entry;

#[cfg_attr(verus_keep_ghost,verus_spec(requires hash_map_inv(old(vars)),
        old(body).requests@.len()<LOCAL_LIMIT,forall |i:LocalId| old(vars)@.contains_key(i) ==> (#[trigger] old(vars)@[i]).binding.slot<old(body).requests@.len(),
        ensures old(body).enters(*final(body),src@,init,old(vars)@,final(vars)@,head)))]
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
        if let Some(Some(decl)) = src.get(*id as usize) {
            if matches!(decl.kind, Some(Kind::Element)) {
                if let Entry::Occupied(slot) = vars.entry(*id) {
                    let local = slot.into_mut();
                    local.binding.slot =
                        body.iterate(local.binding.slot, Sequence::Each(Extent::Live));
                    body.block = body.effects.len();
                    local.version = None;
                    proof_decl! {
                        assert(old(vars)@[*id].binding.slot<old(body).requests@.len());
                        assert(old(body).enters(*body,src@,init,old(vars)@,vars@,head));
                    }
                    return;
                }
            }
        }
    }
    body.boundary(Branch::Loop(head));
    proof_decl! { assert(vars@==old(vars)@); }
}

pub(super) struct Local {
    pub(super) binding: Binding,
    pub(super) imported: bool,
    pub(super) width: Option<perry_contract::types::Integer>,
    pub(super) version: Option<(usize, usize, Register)>,
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==module(src@,id)))]
fn shared(src: &[Option<LocalDeclaration>], id: LocalId) -> bool {
    match src.get(id as usize) {
        Some(Some(d)) => matches!(d.kind, Some(Kind::Module)),
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Local {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==self.induction(head,prior,test,step)))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures final(body).effects@==self.snapshot(*old(body),at,limit), *final(body)==(Summary{effects:final(body).effects,..*old(body)})))]
    pub(super) fn seal(&self, body: &mut Summary, at: usize, limit: super::body::Limit) {
        let v = &self.binding;
        if v.uses.writes || !v.observers.is_empty() || at >= body.effects.len() {
            return;
        }
        if let Effect::Copy(src, Place::Local(dst)) = body.effects[at] {
            if src == v.slot {
                body.effects[at] = Effect::Counter(src, limit, dst);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        linked(src@,id,self,*old(body),*final(body)),
        final(body).bindings@==if self.binding.observers@.len()==0 {old(body).bindings@} else {old(body).bindings@.push(self.binding)}
    ))]
    pub(super) fn finish(self, body: &mut Summary, src: &[Option<LocalDeclaration>], id: LocalId) {
        #[cfg(test)]
        body.locals.insert(id, self.binding.slot);
        if shared(src, id) {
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

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires hash_map_inv(old(vars)),old(body).requests@.len()<LOCAL_LIMIT,
        ensures hash_map_inv(final(vars)),final(vars)@==old(vars)@.insert(id,*final(out)),
        *final(body)==(Summary{requests:final(body).requests,..*old(body)}),
        if old(vars)@.contains_key(id) {*out==old(vars)@[id] && final(body).requests==old(body).requests}
        else {out.binding.slot==old(body).requests@.len() && out.binding.records(seq![]) && !out.imported && out.width is None && out.version is None &&
            final(body).requests@==old(body).requests@.push(Ty::OPEN)}
    ))]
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

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        *final(self)==(Local{version:Some((old(body).block,old(body).calls@.len() as usize,value)),..*old(self)}),old(body).calls@.len()<=usize::MAX,
        final(body).effects@==old(body).effects@.push(Effect::Copy(value,Place::Local(old(self).binding.slot))),
        *final(body)==(Summary{effects:final(body).effects,..*old(body)})
    ))]
    pub(super) fn store(&mut self, body: &mut Summary, value: Register) {
        body.effects
            .push(Effect::Copy(value, Place::Local(self.binding.slot)));
        self.version = Some((body.block, body.calls.len(), value));
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(slot=>ensures slot==old(self).binding.slot,
        *final(self)==(Local{binding:Binding{scope:final(self).binding.scope,..old(self).binding},..*old(self)}),
        generation(src@,id,slot,*old(head),*final(head),lexical,nested,final(self).binding.scope)))]
    pub(super) fn declare(
        &mut self,
        src: &[Option<LocalDeclaration>],
        id: LocalId,
        head: &mut Option<Register>,
        lexical: bool,
        nested: bool,
    ) -> Register {
        let slot = self.binding.slot;
        let kind = match src.get(id as usize) {
            Some(Some(info)) => info.kind,
            _ => None,
        };
        self.binding.scope = match kind {
            Some(Kind::PerIteration) => Scope::Iteration(*head.get_or_insert(slot)),
            Some(Kind::Element) => Scope::Block,
            None if nested && lexical => Scope::Block,
            Some(Kind::Module) | None => Scope::Activation,
        };
        slot
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires hash_map_inv(old(vars)),old(body).requests@.len()<=LOCAL_LIMIT-3,e is LocalSet ==> rhs is Some,
        e matches Expr::LocalGet(i) ==> (old(vars)@.contains_key(*i) ==> old(vars)@[*i].binding.slot < old(body).requests@.len()),
    ensures refresh(src@,e,old(vars)@,*old(body),*final(body),out),
        hash_map_inv(final(vars)),accessed(src@,e,rhs,head,old(vars)@,final(vars)@,*old(body),*final(body),out)
))]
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
    proof_decl! { assert(seq![access] =~= Seq::<Event>::empty().push(access)); }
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
                        && (!shared(src, id) || call == body.calls.len())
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

#[cfg_attr(verus_keep_ghost,verus_spec(at=>
    requires old(owner).requests@.len()<LOCAL_LIMIT,old(owner).effects@.len()<u32::MAX,old(child).arity>0,
        hash_map_inv(old(locals)),hash_map_inv(nested),available(captures@,old(locals)@,nested@),
    ensures at==old(owner).requests@.len(),final(owner).requests@==old(owner).requests@.push(Ty::OPEN),
        connected(*old(owner),*old(child),old(locals)@,*final(owner),*final(child),final(locals)@,nested@,captures@,ty,at,repeated),
        hash_map_inv(final(locals))
))]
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
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant
        hash_map_inv(locals),
        connected(*old(owner),*old(child),old(locals)@,*owner,*child,locals@,nested@,captures@.take(i as int),ty,at,repeated)
    ))]
    for i in 0..captures.len() {
        let id = captures[i];
        proof_decl! {
            let ghost l=old(locals)@;
            let ghost ks=captures@.take(i+1);
            let ghost pri=locals@;
        }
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
        proof_decl! {
            assert(l.dom()=~=locals@.dom());
            assert forall |k| #[trigger] l.contains_key(k) implies registered(l[k],locals@[k],nested@,ks,k,allocation,repeated) by {
                assert(registered(l[k],pri[k],nested@,captures@.take(i as int),k,allocation,repeated));
            }
        }
    }
    at
}
