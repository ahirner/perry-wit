use super::{Idx, IdxVec, InstanceId, TemplateId, body::Summary};

pub(super) struct Frame {
    pub(super) template: TemplateId,
    parent: Option<InstanceId>,
    pub(super) calls: Vec<InstanceId>,
}

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: IdxVec<InstanceId, Frame>,
}

impl Frames {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).room(),ensures old(self).allocated(*final(self),template,None,out)))]
    pub(super) fn root(&mut self, template: TemplateId) -> InstanceId {
        self.allocate(template, None)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).room(),ensures old(self).allocated(*final(self),template,parent,out)))]
    fn allocate(&mut self, template: TemplateId, parent: Option<InstanceId>) -> InstanceId {
        self.items.push(Frame {
            template,
            parent,
            calls: Vec::new(),
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires old(self).room(),old(self).ordered(),owner.index()<old(self).items@.len(),
        ensures old(self).requested(*final(self),owner,template,out)
    ))]
    fn enter(&mut self, owner: InstanceId, template: TemplateId) -> InstanceId {
        let mut ancestor = Some(owner);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant ancestor matches Some(i) ==> i.index() < self.items@.len(),
            decreases match ancestor {None=>0int, Some(i)=>i.index()+1},
        ))]
        while let Some(id) = ancestor {
            let outer = &self.items[id];
            if outer.template == template {
                return id;
            }
            ancestor = outer.parent;
        }
        self.allocate(template, Some(owner))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>
        requires old(self).roots(),old(self).items@.len()<=u32::MAX,
        ensures ok ==> old(self).bounded(*final(self),code@),
            ok ==> final(self).ordered() && final(self).expanded(code@,final(self).items@.len() as int) && final(self).attempts()<=final(self).items@.len()*sites(code@)
    ))]
    pub(super) fn expand(&mut self, code: &IdxVec<TemplateId, Option<Summary>>) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.ordered(),self.expanded(code@,i as int), self.items@.len()<=u32::MAX+1, i<=self.items@.len(),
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
                invariant self.ordered(),self.items@.len()<=u32::MAX+1, i<self.items@.len(),
                    self.items@[i as int].template==template,self.routed(code@,self.items@[i as int],j as nat),
                    forall |k:int| 0<=k<self.items@.len() && k!=i ==> {
                        let frame=#[trigger] self.items@[k];
                        if k<i { self.routed(code@,frame,calls(code@[frame.template.index() as int])) } else { frame.calls@.len()==0 }
                    },
            ))]
            for j in 0..body.calls.len() {
                if self.items.len() > u32::MAX as usize {
                    return false;
                }
                let target = self.enter(owner, body.calls[j].callee);
                self.items[owner].calls.push(target);
            }
            i += 1;
        }
        proof_decl! { work(self.items@,code@); }
        true
    }
}
