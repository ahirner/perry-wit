use super::{Idx, IdxVec, InstanceId, TemplateId, body::Summary, sharing};

pub(super) struct Frame {
    pub(super) template: TemplateId,
    pub(super) calls: Vec<InstanceId>,
}

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: IdxVec<InstanceId, Frame>,
    pub(super) guarded: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires code@.len()<=u32::MAX+1,ensures
    out==limited(quota(roots as nat,code@))
))]
fn allowance(code: &IdxVec<TemplateId, Option<Summary>>, roots: usize) -> usize {
    proof_decl! { reveal(quota); reveal(limited); }
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant count==limited(sites(code@.take(i as int)))))]
    for i in 0..code.len() {
        if let Some(b) = &code[code.id_at(i)] {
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
        final(self).items@==old(self).items@.push(final(self).items@.last()),
        final(self).items@.last().template==template,final(self).items@.last().calls@.len()==0
    ))]
    pub(super) fn allocate(&mut self, template: TemplateId) -> InstanceId {
        self.items.push(Frame {
            template,
            calls: Vec::new(),
        })
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>
        requires code@.len()<=u32::MAX+1,old(self).roots(),old(self).items@.len()<=u32::MAX,
        ensures old(self).bounded(*final(self),code@),
            old(self).known(code@) && sharing::defined(code@) ==> ok,
            final(self).guarded ==> final(self).attempts()==limited(quota(old(self).items@.len(),code@)) || final(self).items@.len()>u32::MAX,
            ok && !final(self).guarded ==> old(self).exact(*final(self),code@)
    ))]
    pub(super) fn expand(&mut self, code: &IdxVec<TemplateId, Option<Summary>>) -> bool {
        let roots = self.items.len();
        let mut left = allowance(code, roots);
        proof_decl! {
            let ghost mut birth:Birth=Seq::new(roots as nat,|_:int| None);
            let ghost bound=quota(roots as nat,code@);
            assert(limited(bound)<=bound) by { reveal(limited); }
            old(self).start(code@);
        }
        let Some(mask) = sharing::reusable(code) else {
            return false;
        };
        let mut recent = vec![(0usize, 0usize); code.len()];
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant !self.guarded, self.items@.len()<=u32::MAX+1, i<=self.items@.len(), recent@.len()==code@.len(),
                self.items@.len()<=roots+self.attempts(),self.attempts()+left==limited(bound),
                old(self).known(code@) && sharing::defined(code@) ==> self.known(code@),
                self.origins(*old(self),birth),self.expanded(code@,mask@,birth,i as int,0),
            decreases u32::MAX+1-i,
        ))]
        while i < self.items.len() {
            let owner = self.items.id_at(i);
            let template = self.items[owner].template;
            if template.index() >= code.len() {
                return false;
            }
            let Some(body) = &code[template] else {
                return false;
            };
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant !self.guarded,self.items@.len()<=u32::MAX+1, i<self.items@.len(), recent@.len()==code@.len(),
                    self.items@.len()<=roots+self.attempts(),self.attempts()+left==limited(bound),
                    old(self).known(code@) && sharing::defined(code@) ==> self.known(code@),self.origins(*old(self),birth),
                    j>0 ==> body.calls@[j-1].callee.index()<recent@.len() && recent@[body.calls@[j-1].callee.index() as int]==(i,(j-1) as usize),
                    self.items@[i as int].template==template,self.expanded(code@,mask@,birth,i as int,j as nat),
            ))]
            for j in 0..body.calls.len() {
                if left == 0 || self.items.len() > u32::MAX as usize {
                    self.guarded = true;
                    return true;
                }
                left -= 1;
                let site = &body.calls[j];
                let key = site.callee.index();
                proof_decl! { if sharing::defined(code@) { sharing::callee(code@,template.index() as int,j as int); } }
                if key >= code.len() {
                    return false;
                }
                let (caller, at) = recent[key];
                recent[key] = (i, j);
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
                    self.items[owner].calls[at]
                } else {
                    proof_decl! { let ghost prev=self.items@; }
                    let id = self.allocate(site.callee);
                    proof_decl! {
                        birth=birth.push(Some((i,j)));
                        assert(self.items@.drop_last() =~= prev);
                    }
                    id
                };
                self.items[owner].calls.push(target);
            }
            i += 1;
        }
        proof_decl! { assert(old(self).complete(*self,code@,mask@,birth)); }
        true
    }
}
