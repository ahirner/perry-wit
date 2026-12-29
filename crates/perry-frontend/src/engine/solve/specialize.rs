use super::{Idx, InstanceId, TemplateId, body::Summary, sharing};

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) targets: Vec<InstanceId>,
    pub(super) callbacks: super::HashMap<(u32, usize), InstanceId>,
}

pub(super) enum Expansion {
    Complete,
    Exhausted,
}

impl Frames {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).items@.len()<=u32::MAX,ensures
        out.index()==old(self).items@.len(),
        final(self).items@==old(self).items@.push(template),final(self).targets==old(self).targets,final(self).callbacks==old(self).callbacks
    ))]
    pub(super) fn allocate(&mut self, template: TemplateId) -> InstanceId {
        let id = InstanceId(self.items.len() as u32);
        self.items.push(template);
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>
        requires old(self).items@.len()<=u32::MAX,old(self).known(code@),sharing::defined(code@),
            old(recent)@.len()==code@.len(),mask@.len()==code@.len(),old(self).targets@.len()<=limit,initial<=old(self).items@.len(),
            old(self).active(code@,mask@,initial as nat,begin as int),
            forall |p| old(self).callbacks@.contains_key(p) ==> (#[trigger] old(self).callbacks@[p]).0<old(self).items@.len(),
        ensures final(recent)@.len()==code@.len(),final(self).placed(*old(self),code@,mask@,initial as nat,limit as nat,ok==Expansion::Exhausted)
    ))]
    pub(super) fn expand(
        &mut self,
        code: &[Summary],
        begin: usize,
        initial: usize,
        mask: &[bool],
        limit: usize,
        recent: &mut [usize],
    ) -> Expansion {
        proof_decl! {
            let ghost mut birth:Birth=choose |b| self.fresh(b,initial as nat) && #[trigger] self.expanded(code@,mask@,b,begin as int,0);
        }
        let mut i = begin;
        let mut first = self.targets.len();
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.items@.len()<=u32::MAX+1, i<=self.items@.len(), recent@.len()==code@.len(),
                self.prefix(*old(self)),self.targets@.len()<=limit,
                self.items@.len()+old(self).targets@.len()<=old(self).items@.len()+self.targets@.len(),
                first==self.offset(code@,i as int), first+j==self.targets@.len(),
                self.known(code@),self.fresh(birth,initial as nat),self.expanded(code@,mask@,birth,i as int,j as nat),
                j>0 ==> i<self.items@.len() && {
                    let b=code@[self.items@[i as int].index() as int];
                    let p=b.calls@[j-1].callee.index();
                    j<=b.calls@.len() && p<recent@.len() && recent@[p as int]==j-1
                },
            decreases u32::MAX+1-i, limit-self.targets@.len(),
        ))]
        while i < self.items.len() {
            let owner = InstanceId(i as u32);
            let template = self.items[i];
            let body = &code[template.index()];
            if j == body.calls.len() {
                proof_decl! {self.next(code@,i as int);}
                first = self.targets.len();
                i += 1;
                j = 0;
                continue;
            }
            if self.targets.len() == limit || self.items.len() > u32::MAX as usize {
                proof_decl! { assert(self.expanded(code@,mask@,birth,i as int,j as nat)); }
                return Expansion::Exhausted;
            }
            let site = &body.calls[j];
            let key = site.callee.index();
            let at = recent[key];
            recent[key] = j;
            proof_decl! {let ghost before=*self; let ghost links=birth;}
            let target = if mask[key]
                && site.callee == template
                && site.inputs.receiver.is_none()
                && site.inputs.spread.is_none()
                && body.rest.is_none()
                && sharing::same(&body.parameters, &site.inputs.arguments)
            {
                owner
            } else if mask[key] && at < j && sharing::same_binding(&body.calls[at], site) {
                proof_decl! { assert(before.routes(code@,mask@,links,i as int,at as int)); }
                self.targets[first + at]
            } else {
                let id = self.allocate(site.callee);
                proof_decl! { birth=birth.push(Some((i,j))); }
                id
            };
            self.targets.push(target);
            proof_decl! {
                assert(self.prefix(*old(self))) by {
                    assert(self.items@.take(old(self).items@.len() as int) =~= old(self).items@);
                    assert(self.targets@.take(old(self).targets@.len() as int) =~= old(self).targets@);
                }
                assert forall |a:int| 0<=a<=i implies #[trigger] self.offset(code@,a)==before.offset(code@,a)
                    by {assert(self.items@.take(a) =~= before.items@.take(a));}
                assert forall |a:int,h:int| 0<=a<=i && 0<=h && before.offset(code@,a)+h<before.targets@.len() && before.routes(code@,mask@,links,a,h)
                    implies #[trigger] self.routes(code@,mask@,birth,a,h) by {}
                if j>0 {assert(self.routes(code@,mask@,birth,i as int,j-1));}
                assert(self.routes(code@,mask@,birth,i as int,j as int));
            }
            j += 1;
        }
        proof_decl! { assert(self.expanded(code@,mask@,birth,i as int,0)); }
        Expansion::Complete
    }
}
