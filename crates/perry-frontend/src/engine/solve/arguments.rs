use super::{
    TemplateId, Ty, TypeTable,
    body::{Effect, Summary},
    member::{Key, Port},
    property::{Property, Provenance, Value},
    root::Contract,
};
use crate::engine::types::Aggregate;
use crate::engine::{
    relation::{LOCAL_LIMIT, Place, Register},
    types::TyKind,
};

impl Summary {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires body.defined(),old(self).requests@.len()==0,old(self).calls@.len()==0,old(self).effects@.len()==0,
        ensures ok ==> final(self).contract==contract && final(self).asynchronous==body.asynchronous,final(self).adapter(t,callee,params(contract,t,body),body.asynchronous,ok)))]
    pub(super) fn adapt(
        &mut self,
        t: &TypeTable,
        callee: TemplateId,
        contract: Option<Contract>,
        body: &Summary,
    ) -> bool {
        let mut inputs = match contract {
            Some(c) => {
                let mut v = Vec::new();
                v.extend_from_slice(t.ty_slice(c.params));
                v
            }
            None => {
                let mut v = Vec::with_capacity(body.arity as usize);
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant v@==params(None,t,body).take(i as int)))]
                for i in 0..body.arity as usize {
                    let ty = body.requests[i];
                    v.push(if ty == Ty::OPEN { Ty::DYNAMIC } else { ty });
                    proof_decl! { assert(v@ =~= params(None,t,body).take(i+1)); }
                }
                v
            }
        };
        let arity = inputs.len();
        proof_decl! { assert(inputs@ =~= params(contract,t,body)); let ghost params=inputs@; }
        let mut arguments = Vec::with_capacity(arity);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant arity<=inputs.len(),i<=inputs.len(),i<=LOCAL_LIMIT,self.calls@.len()==0,
                (inputs@,self.effects@)==expansion(t,params,i as nat),
                arguments@==positions(params.len(),i as nat),
            decreases LOCAL_LIMIT-i
        ))]
        while i < inputs.len() {
            if inputs.len() >= LOCAL_LIMIT as usize {
                return false;
            }
            let reg = i as Register;
            if i < arity {
                arguments.push(reg);
            }
            let ty = inputs[i];
            let kind = t.kind(ty);
            match kind {
                TyKind::Union(_) => {}
                TyKind::Fixed(_)
                | TyKind::Indexed { .. }
                | TyKind::Promise(..)
                | TyKind::WitCarrier(_) => self.effects.push(Effect::Allocate(reg, ty)),
                TyKind::Open | TyKind::Dynamic => self.effects.push(Effect::Literal(
                    reg,
                    Value {
                        ty,
                        origin: Provenance::Open,
                    },
                )),
                _ => self.effects.push(Effect::Literal(reg, Value::scalar(ty))),
            }
            let n = match kind {
                TyKind::Union(s) | TyKind::Fixed(Aggregate::Tuple(s)) => t.ty_slice(s).len(),
                TyKind::Fixed(Aggregate::Array(_)) => 1,
                TyKind::Fixed(Aggregate::Record(props)) | TyKind::Indexed { props, .. } => {
                    t.object_slice(props).len()
                }
                _ => 0,
            };
            if n >= LOCAL_LIMIT as usize - inputs.len() {
                return false;
            }
            proof_decl! {
                let ghost start=(inputs@,self.effects@);
                let ghost kids=children(t,ty);
                assert(n==kids.len());
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant self.calls@.len()==0,(inputs@,self.effects@)==descend(start,reg,kids,j as nat),
                    inputs.len()==start.0.len()+j
            ))]
            for j in 0..n {
                let child = inputs.len() as Register;
                let (ty, key, optional) = match kind {
                    TyKind::Fixed(Aggregate::Record(props)) | TyKind::Indexed { props, .. } => {
                        let f = t.object_slice(props)[j];
                        (f.ty, Some(Property::Field(f.name)), f.optional)
                    }
                    TyKind::Fixed(Aggregate::Array(x)) => (x, Some(Property::Element), false),
                    TyKind::Fixed(Aggregate::Tuple(s)) => {
                        (t.ty_slice(s)[j], Some(Property::Item(j as u32)), false)
                    }
                    TyKind::Union(s) => (t.ty_slice(s)[j], None, false),
                    _ => unreachable!(),
                };
                inputs.push(ty);
                if optional {
                    self.effects
                        .push(Effect::Literal(child, Value::scalar(Ty::VOID)));
                }
                match key {
                    Some(k) => self.member(reg, Key::Fixed(k), Port::Write(child)),
                    None => self.effects.push(Effect::Copy(child, Place::Local(reg))),
                }
            }
            proof_decl! {assert(arguments@ =~= positions(params.len(),(i+1) as nat));}
            i += 1;
        }
        if i >= LOCAL_LIMIT as usize - (body.asynchronous as usize) {
            return false;
        }
        self.requests = inputs;
        let result = self.call(super::body::Callee::Direct(callee), arguments, None, None);
        let result = if body.asynchronous {
            self.resume(result, super::body::Suspension::Forward)
        } else {
            result
        };
        self.effects.push(Effect::Copy(result, Place::Result));
        self.asynchronous = body.asynchronous;
        self.contract = contract;
        true
    }
}
