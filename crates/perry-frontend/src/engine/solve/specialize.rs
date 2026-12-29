use super::{Idx, InstanceId, TemplateId, body::Summary, sharing};

#[derive(Default)]
pub(super) struct Frames {
    pub(super) items: Vec<TemplateId>,
    pub(super) targets: Vec<Target>,
    pub(super) callbacks: super::HashMap<(u32, usize), InstanceId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Route {
    Entry { recursive: bool },
    Repeat(usize),
    Recur,
    Shared,
    General,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Target {
    pub(super) id: InstanceId,
    pub(super) route: Route,
}

pub(super) enum Expansion {
    Complete,
    Exhausted,
}

#[derive(Clone, Copy)]
struct Column {
    first: Option<InstanceId>,
    recent: usize,
    count: usize,
}

#[derive(Clone, Copy)]
struct Entry {
    parent: Option<InstanceId>,
    recursive: bool,
    merged: bool,
}

pub(super) struct Applications {
    columns: Vec<Column>,
    ancestry: Vec<Entry>,
    capacity: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Applications {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires id.0<self.size(),ensures out==self.joint(id)))]
    pub(super) fn shared(&self, id: InstanceId) -> bool {
        self.ancestry[id.index()].merged
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==self.any(),!out ==> forall |id:InstanceId| id.0<self.size() ==> !#[trigger] self.joint(id)))]
    pub(super) fn shared_calls(&self) -> bool {
        self.ancestry
            .iter()
            .position(
                #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out==e.merged))]
                |e: &Entry| -> bool { e.merged },
            )
            .is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures forall |c:Code,f:Frames| c.len()==templates && limited(sharing::sites(c))==sites ==> #[trigger] out.fits(f,c,0) && !out.any() && out.size()==0))]
    pub(super) fn new(templates: usize, sites: usize, roots: usize) -> Self {
        Self {
            columns: vec![
                Column {
                    first: None,
                    recent: 0,
                    count: 0
                };
                templates
            ],
            ancestry: Vec::with_capacity(roots),
            capacity: sites,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.ordered(),owner.0<frames@.len()==self.size()<=u32::MAX,
            callee.0<self.columns@.len(),self.covers(frames@,callee.0 as int),self.capacity>0,
        ensures ({
            let id=out.id.0 as int;
            let col=self.columns@[callee.0 as int];
            &&& frames@[owner.0 as int]==callee && same ==> id==owner.0
            &&& out.route is Entry || (id<self.size() && frames@[id]==callee)
            &&& match out.route {
                Route::Entry{..}=>id==self.size() && col.count<self.capacity,
                Route::Recur=>id<=owner.0 && forall |b:Birth,lo:int| lo<=owner.0 && #[trigger] self.parents(b,lo) ==> ancestor(b,owner.0 as int,id),
                Route::Shared=>pooled,
                Route::General=>col.count==self.capacity,
                Route::Repeat(_)=>false,
            }
        })
    ))]
    fn choose(
        &self,
        frames: &[TemplateId],
        owner: InstanceId,
        callee: TemplateId,
        same: bool,
        pooled: bool,
    ) -> Target {
        let col = self.columns[callee.index()];
        let prior = if frames[owner.index()] == callee {
            proof_decl! {
                let ghost i=owner.0 as int;
                assert forall |b:Birth| #[trigger] ancestor(b,i,i) by {follow(parent(b.take(i+1),i),None,i);}
            }
            Some(owner)
        } else if col.first.is_some() || frames[0] == callee {
            self.ancestor(frames, owner, callee)
        } else {
            None
        };
        match prior {
            Some(id) if same || self.ancestry[id.index()].recursive => {
                return Target {
                    id,
                    route: Route::Recur,
                };
            }
            _ => {}
        }
        if let Some(id) = col.first {
            if col.count == self.capacity {
                return Target {
                    id,
                    route: Route::General,
                };
            }
            if pooled && prior.is_none() {
                return Target {
                    id,
                    route: Route::Shared,
                };
            }
        }
        Target {
            id: InstanceId(frames.len() as u32),
            route: Route::Entry {
                recursive: prior.is_some(),
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        requires self.ordered(),i.0<frames@.len()==self.ancestry@.len(),
        ensures out matches Some(k) ==> k.0<=i.0 && frames@[k.0 as int]==template &&
            forall |b:Birth,lo:int| lo<=i.0 && #[trigger] self.parents(b,lo) ==> ancestor(b,i.0 as int,k.0 as int)
    ))]
    fn ancestor(
        &self,
        frames: &[TemplateId],
        mut i: InstanceId,
        template: TemplateId,
    ) -> Option<InstanceId> {
        proof_decl! {
            let ghost start=i.0 as int;
            assert forall |b:Birth| #[trigger] ancestor(b,start,start) by {follow(parent(b.take(start+1),start),None,start);}
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant i.0<=start,
            forall |b:Birth,lo:int| lo<=start && #[trigger] self.parents(b,lo) ==> lo<=i.0 && ancestor(b,start,i.0 as int),
            decreases i.0))]
        loop {
            let at = i.index();
            if frames[at] == template {
                return Some(i);
            }
            match self.ancestry[at].parent {
                Some(p) => {
                    proof_decl! {
                        assert forall |b:Birth,lo:int| lo<=start && #[trigger] self.parents(b,lo) implies lo<=p.0 && ancestor(b,start,p.0 as int)
                            by {assert(b[at as int] matches Some((k,_)) && k==p.0);follow(parent(b.take(start+1),start),Some(at as int),p.0 as int);}
                    }
                    i = p;
                }
                None => return None,
            }
        }
    }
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
            old(table).fits(*old(self),code@,begin as int),old(table).marks(*old(self),pooled@),Applications::candidate(code@,pooled@),
            mask@.len()==code@.len(),old(self).targets@.len()<=limit,_initial<=old(self).items@.len(),
            old(self).active(code@,mask@,_initial as nat,begin as int),limit==limited(quota(_initial as nat,code@)),
            begin==0 ==> old(self).items@.len()==_initial && old(self).targets@.len()==0,
            forall |p| old(self).callbacks@.contains_key(p) ==> (#[trigger] old(self).callbacks@[p]).0<old(self).items@.len(),
        ensures final(self).placed(*old(self),code@,mask@,_initial as nat,limit as nat,ok==Expansion::Exhausted),
            ok==Expansion::Complete ==> final(table).size()==final(self).items@.len() && final(table).fits(*final(self),code@,final(self).items@.len() as int) && final(table).marks(*final(self),pooled@),
            ok==Expansion::Exhausted ==> begin!=0 || _initial+limit>u32::MAX
    ))]
    pub(super) fn expand(
        &mut self,
        code: &[Summary],
        begin: usize,
        _initial: usize,
        mask: &[bool],
        limit: usize,
        table: &mut Applications,
        pooled: &[bool],
    ) -> Expansion {
        proof_decl! {
            let ghost mut birth:Birth=choose |b| self.fresh(b,_initial as nat) && #[trigger] self.expanded(code@,mask@,b,begin as int,0);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            begin<=table.ancestry@.len()<=self.items@.len(),table.ordered(),table.marks(*self,pooled@),
            forall |k:int| begin<=k<table.ancestry@.len() ==> (#[trigger] table.ancestry@[k]).parent is None,
            decreases self.items@.len()-table.ancestry@.len()))]
        while table.ancestry.len() < self.items.len() {
            table.ancestry.push(Entry {
                parent: None,
                recursive: false,
                merged: false,
            });
        }
        proof_decl! {
            assert(self.prefix(*old(self))) by {reveal(Frames::prefix);}
            assert forall |k:int| 0<=k<code@.len() implies #[trigger] table.covers(self.items@,k)
                by {assert(old(table).covers(self.items@,k));}
            assert(begin==0 ==> table.sized(self.items@,_initial as nat)) by {broadcast use Seq::<_>::lemma_filter_len;}
        }
        let mut i = begin;
        let mut first = self.targets.len();
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant self.items@.len()<=u32::MAX+1,begin<=i<=self.items@.len(),
                table.fits(*self,code@,self.items@.len() as int),table.marks(*self,pooled@),table.parents(birth,begin as int),
                begin==0 ==> table.sized(self.items@,_initial as nat),
                self.prefix(*old(self)),self.targets@.len()<=limit,
                self.callbacks==old(self).callbacks,old(self).items@.len()<=self.items@.len(),
                self.items@.len()+old(self).targets@.len()<=old(self).items@.len()+self.targets@.len(),
                first==self.offset(code@,i as int),first+j==self.targets@.len(),
                self.known(code@),self.fresh(birth,_initial as nat),self.expanded(code@,mask@,birth,i as int,j as nat),
                j>0 ==> i<self.items@.len() && {
                    let b=code@[self.items@[i as int].index() as int];
                    let p=b.calls@[j-1].callee.index();
                    j<=b.calls@.len() && p<table.columns@.len() && table.columns@[p as int].recent==j-1
                },
            decreases u32::MAX+1-i, limit-self.targets@.len()
        ))]
        while i < self.items.len() {
            let owner = InstanceId(i as u32);
            let template = self.items[i];
            let body = &code[template.index()];
            if j == body.calls.len() {
                proof_decl! {
                    self.next(code@,i as int);
                    assert forall |k:int| 0<=k<birth.len() implies #[trigger] self.created(code@,birth,i+1,0,k)
                        by {assert(self.created(code@,birth,i as int,j as nat,k));}
                }
                first = self.targets.len();
                i += 1;
                j = 0;
                continue;
            }
            if self.targets.len() == limit || self.items.len() > u32::MAX as usize {
                proof_decl! {
                    if begin==0 {
                        table.room(*self,code@,_initial as nat,i as int,j as int);
                        reveal(limited);
                    }
                }
                return Expansion::Exhausted;
            }
            proof_decl! {
                if table.capacity==0 {
                    assert(limit==0) by {
                        reveal(limited);reveal(quota);
                        assert(sharing::sites(code@)==0);
                        vstd::arithmetic::mul::lemma_mul_by_zero_is_zero(_initial+sharing::sites(code@));
                    }
                }
            }
            let call = &body.calls[j];
            let key = call.callee.index();
            let mut col = table.columns[key];
            let at = col.recent;
            let share = mask[key];
            proof_decl! {let ghost before=*self; let ghost links=birth;let ghost was=*table;assert(table.covers(self.items@,key as int));}
            let target = if share && at < j && sharing::same_binding(&body.calls[at], call) {
                proof_decl! {assert(before.routes(code@,mask@,links,i as int,at as int));}
                Target {
                    id: self.targets[first + at].id,
                    route: Route::Repeat(at),
                }
            } else {
                table.choose(&self.items, owner, call.callee, share, pooled[key])
            };
            match target.route {
                Route::Entry { recursive } => {
                    let id = self.allocate(call.callee);
                    proof_decl! {birth=birth.push(Some((i as int,j as int)));}
                    table.ancestry.push(Entry {
                        parent: Some(owner),
                        recursive,
                        merged: false,
                    });
                    if col.first.is_none() {
                        col.first = Some(id);
                    }
                    col.count += 1;
                }
                Route::Shared => table.ancestry[target.id.index()].merged = true,
                Route::General | Route::Recur | Route::Repeat(_) => {}
            }
            col.recent = j;
            table.columns[key] = col;
            self.targets.push(target);
            proof_decl! {
                before.maintain(*old(self),*self,call.callee,target);
                was.registered(*table,before.items@,self.items@,call.callee,_initial as nat,target.route is Entry,begin==0);
                assert(table.fits(*self,code@,self.items@.len() as int));
                assert(table.parents(birth,begin as int));
                assert(table.marks(*self,pooled@));
                assert(begin==0 ==> table.sized(self.items@,_initial as nat));
                assert(self.offset(code@,i as int)==first) by {assert(self.items@.take(i as int) =~= before.items@.take(i as int));}
                if j>0 {assert(before.routes(code@,mask@,links,i as int,j-1));}
                assert(self.routes(code@,mask@,birth,i as int,j as int)) by {assert(birth.take(i+1) =~= links.take(i+1));}
                before.push(*self,code@,mask@,links,birth,i as int,j as int,target);
            }
            j += 1;
        }
        proof_decl! {assert(self.expanded(code@,mask@,birth,i as int,0));}
        Expansion::Complete
    }
}
