use super::{Idx, InstanceId, TemplateId, body::Summary, sharing};

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) targets: Vec<InstanceId>,
    pub(super) guarded: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires code@.len()<=u32::MAX+1,ensures
    out==limited(quota(roots as nat,code@))
))]
fn allowance(code: &[Option<Summary>], roots: usize) -> usize {
    proof_decl! { reveal(quota); reveal(limited); }
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant count==limited(sites(code@.take(i as int)))))]
    for i in 0..code.len() {
        if let Some(b) = &code[i] {
            count = count.saturating_add(b.calls.len());
        }
        proof_decl! { assert(code@.take(i+1).drop_last() =~= code@.take(i as int)); }
    }
    let limit = count.saturating_add(roots);
    proof_decl! {
        let ghost n=sites(code@);
        assert(limit*count<=(roots+n)*n) by(nonlinear_arith) requires limit<=roots+n,count<=n;
        if count>0 && limit==usize::MAX {
            assert(limit*count>=limit) by(nonlinear_arith) requires count>0;
        }
    }
    count.saturating_mul(limit)
}

impl Frames {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).items@.len()<=u32::MAX,ensures
        out.index()==old(self).items@.len(),final(self).guarded==old(self).guarded,
        final(self).items@==old(self).items@.push(template),final(self).targets==old(self).targets
    ))]
    pub(super) fn allocate(&mut self, template: TemplateId) -> InstanceId {
        let id = InstanceId(self.items.len() as u32);
        self.items.push(template);
        id
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>
        requires code@.len()<=u32::MAX+1,old(self).roots(),old(self).items@.len()<=u32::MAX,old(self).known(code@),sharing::defined(code@),
        ensures old(self).limited_by(*final(self),code@),
            ok,
            final(self).guarded ==> old(self).exhausted(*final(self),code@),
            ok && !final(self).guarded ==> old(self).exact(*final(self),code@)
    ))]
    pub(super) fn expand(&mut self, code: &[Option<Summary>]) -> bool {
        let roots = self.items.len();
        let limit = allowance(code, roots);
        proof_decl! {
            let ghost mut birth:Birth=Seq::new(roots as nat,|_:int| None);
            let ghost bound=quota(roots as nat,code@);
            assert(limited(bound)<=bound) by { reveal(limited); }

        }
        let Some(mask) = sharing::reusable(code) else {
            return false;
        };
        let mut recent = vec![(0usize, 0usize); code.len()];
        let mut i = 0;
        let mut first = 0;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant !self.guarded, self.items@.len()<=u32::MAX+1, i<=self.items@.len(), recent@.len()==code@.len(),
                self.items@.len()<=roots+self.targets@.len()<=roots+limited(bound),
                first==self.offset(code@,i as int), first+j==self.targets@.len(),
                self.known(code@),self.origins(*old(self),birth),self.expanded(code@,mask@,birth,i as int,j as nat),
                j>0 ==> i<self.items@.len() && {
                    let b=code@[self.items@[i as int].index() as int]->Some_0;
                    let p=b.calls@[j-1].callee.index();
                    j<=b.calls@.len() && p<recent@.len() && recent@[p as int]==(i,(j-1) as usize)
                },
            decreases u32::MAX+1-i, limit-self.targets@.len(),
        ))]
        while i < self.items.len() {
            let owner = InstanceId(i as u32);
            let template = self.items[i];
            let body = code[template.index()].as_ref().unwrap();
            if j == body.calls.len() {
                proof_decl! {self.next(code@,i as int);}
                first = self.targets.len();
                i += 1;
                j = 0;
                continue;
            }
            if self.targets.len() == limit || self.items.len() > u32::MAX as usize {
                self.guarded = true;
                proof_decl! { assert(self.origins(*old(self),birth)); }
                return true;
            }
            let site = &body.calls[j];
            let key = site.callee.index();
            proof_decl! { sharing::callee(code@,template.index() as int,j as int); }
            let (caller, at) = recent[key];
            recent[key] = (i, j);
            proof_decl! {let ghost before=*self;}
            let target = if mask[key]
                && site.callee == template
                && site.receiver.is_none()
                && site.spread.is_none()
                && body.rest.is_none()
                && sharing::same(&body.parameters, &site.arguments)
            {
                owner
            } else if mask[key]
                && caller == i
                && at < j
                && sharing::same_binding(&body.calls[at], site)
            {
                proof_decl! { assert(self.targets@[first+at] == before.target(code@,i as int,at as int)); }
                self.targets[first + at]
            } else {
                let id = self.allocate(site.callee);
                proof_decl! { birth=birth.push(Some((i,j))); }
                id
            };
            self.targets.push(target);
            proof_decl! {
                assert forall |a:int| 0<=a<=i implies #[trigger] self.offset(code@,a)==before.offset(code@,a)
                    by {assert(self.items@.take(a) =~= before.items@.take(a));}
                assert forall |a:int,h:int| 0<=a<=i && 0<=h && before.offset(code@,a)+h<before.targets@.len()
                    implies #[trigger] self.target(code@,a,h)==before.target(code@,a,h) by {}
                assert(self.target(code@,i as int,j as int)==target);
            }
            j += 1;
        }
        proof_decl! { assert(old(self).complete(*self,code@,mask@,birth)); }
        true
    }
}
