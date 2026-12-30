use super::{
    TemplateId, Ty, TypeTable,
    arithmetic::Expression,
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
        ensures ok ==> final(self).contract==contract && final(self).asynchronous==body.asynchronous,final(self).adapter(t,callee,observer,params(contract,t,body),body.asynchronous,ok)))]
    pub(super) fn adapt(
        &mut self,
        t: &TypeTable,
        callee: TemplateId,
        observer: Option<TemplateId>,
        contract: Option<Contract>,
        body: &Summary,
    ) -> bool {
        let inputs = match contract {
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
        proof_decl! {assert(inputs@ =~= params(contract,t,body));}
        if !self.expand(t, inputs, 0)
            || self.requests.len()
                >= LOCAL_LIMIT as usize
                    - (body.asynchronous as usize)
                    - (observer.is_some() as usize)
        {
            return false;
        }
        let mut arguments = Vec::with_capacity(arity);
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant arguments@==positions(i as nat)))]
        for i in 0..arity {
            arguments.push(i as Register);
            proof_decl! {assert(arguments@ =~= positions((i+1) as nat));}
        }
        let result = self.call(super::body::Callee::Direct(callee), arguments, None, None);
        let result = if body.asynchronous {
            self.resume(result, super::body::Suspension::Forward)
        } else {
            result
        };
        let result = if let Some(id) = observer {
            self.call(super::body::Callee::Direct(id), vec![result], None, None)
        } else {
            result
        };
        self.effects.push(Effect::Copy(result, Place::Result));
        self.asynchronous = body.asynchronous;
        self.contract = contract;
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires old(self).blank(),
        ensures ok ==> final(self).external(t,contract,asynchronous)))]
    pub(super) fn import(&mut self, t: &TypeTable, contract: Contract, asynchronous: bool) -> bool {
        let mut inputs = Vec::new();
        inputs.extend_from_slice(t.ty_slice(contract.params));
        let n = inputs.len();
        if n >= LOCAL_LIMIT as usize {
            return false;
        }
        proof_decl! {assert(inputs@ =~= t.members(contract.params));}
        inputs.push(contract.result);
        if !self.expand(t, inputs, n) {
            return false;
        }
        self.arity = n as u32;
        self.contract = Some(contract);
        self.asynchronous = asynchronous;
        self.effects.push(Effect::Copy(self.arity, Place::Result));
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>requires old(self).blank(),first<=inputs@.len(),first<LOCAL_LIMIT,
        ensures ok ==> {
            let n=final(self).requests@.len();
            &&& *final(self)==(Summary{requests:final(self).requests,effects:final(self).effects,entry:final(self).entry,..*old(self)})
            &&& final(self).entry==final(self).effects@.len()
            &&& inputs@.len()<=n<LOCAL_LIMIT && (final(self).requests@,final(self).effects@)==expansion(t,inputs@,first as nat,n)
        }, !ok ==> overflow(t,inputs@,first as nat,0)))]
    fn expand(&mut self, t: &TypeTable, mut inputs: Vec<Ty>, first: usize) -> bool {
        proof_decl! {let ghost params=inputs@;}
        let mut i = first;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant params.len()<=inputs.len(),first<=i,i<=inputs.len(),i<=LOCAL_LIMIT,*self==(Summary{effects:self.effects,..*old(self)}),
                (inputs@,self.effects@)==expansion(t,params,first as nat,i as nat),
            decreases LOCAL_LIMIT-i
        ))]
        while i < inputs.len() {
            if inputs.len() >= LOCAL_LIMIT as usize {
                proof_decl! {assert(overflow(t,params,first as nat,0));}
                return false;
            }
            let reg = i as Register;
            let ty = inputs[i];
            let kind = t.kind(ty);
            match kind {
                TyKind::Union(_) => {}
                TyKind::Fixed(_)
                | TyKind::Indexed { .. }
                | TyKind::Promise(..)
                | TyKind::Native(_) => self.effects.push(Effect::Allocate(reg, ty)),
                TyKind::Open | TyKind::Dynamic => self.effects.push(Effect::Compute(
                    Expression::Constant(Value {
                        ty,
                        origin: Provenance::Open,
                    }),
                    reg,
                )),
                _ => self.effects.push(Effect::Compute(
                    Expression::Constant(Value::scalar(ty)),
                    reg,
                )),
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
                proof_decl! {assert(overflow(t,params,first as nat,0));}
                return false;
            }
            proof_decl! {
                let ghost start=(inputs@,self.effects@);
                let ghost kids=children(t,ty);
                assert(n==kids.len());
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant *self==(Summary{effects:self.effects,..*old(self)}),(inputs@,self.effects@)==descend(start,reg,kids,j as nat),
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
                    self.effects.push(Effect::Compute(
                        Expression::Constant(Value::scalar(Ty::VOID)),
                        child,
                    ));
                }
                match key {
                    Some(k) => self.member(reg, Key::Fixed(k), Port::Write(child)),
                    None => self.effects.push(Effect::Copy(child, Place::Local(reg))),
                }
            }
            i += 1;
        }
        if i >= LOCAL_LIMIT as usize {
            return false;
        }
        self.entry = self.effects.len();
        self.requests = inputs;
        true
    }
}
