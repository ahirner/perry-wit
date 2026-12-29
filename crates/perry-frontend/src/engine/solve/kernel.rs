use super::{
    Idx, InstanceId, Reader, TemplateId, TypeTable,
    agenda::{Agenda, Dispatch},
    body::Summary,
    root::FramePlan,
    specialize::{Applications, Expansion, Frames},
    transfer::Transfer,
};

use crate::engine::construction::Interner;

#[derive(Default)]
pub(super) struct Kernel {
    #[cfg(test)]
    pub(super) fixture: u32,
    pub(super) frames: Frames,
    pub(super) agenda: Agenda,
    pub(super) rows: Transfer,
}

pub(super) enum Closure {
    Specialized(Vec<FramePlan>),
    Guarded,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>requires frames.prepared(code@),
        ensures out matches Ok(c) ==> exists |k:Kernel| k.frames==frames && k.ready(code@,types) && #[trigger] k.terminal::<I>(code,types,c)))]
pub(super) fn seal<I: Interner>(
    frames: Frames,
    code: &[Summary],
    types: &TypeTable,
    render: I,
) -> Result<Option<(Frames, Closure)>, I::Error> {
    let mut kernel = Kernel {
        frames,
        agenda: Agenda::default(),
        rows: Transfer::default(),
        #[cfg(test)]
        fixture: 0,
    };
    proof_decl! {kernel.rows.begin(types);let ghost start=kernel;}
    let outcome = kernel.close(code, types, render)?;
    let result = match outcome {
        Some(plan) => Some((kernel.frames, plan)),
        None => None,
    };
    proof_decl! {assert(start.terminal::<I>(code,types,result));}
    Ok(result)
}

impl Kernel {
    #[cfg(test)]
    pub(super) fn inspect<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        render: I,
    ) -> Result<Option<Closure>, I::Error> {
        self.close(code, types, render)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(self).ready(code@,types),
        ensures out matches Ok(c) ==> old(self).completed::<I>(*final(self),code,types,c),
            out matches Ok(c) ==> final(self).independent(code,types,c)
    ))]
    fn close<I: Interner>(
        &mut self,
        code: &[Summary],
        types: &TypeTable,
        render: I,
    ) -> Result<Option<Closure>, I::Error> {
        let roots = self.frames.items.len();
        let Some((mask, limit, sites)) =
            super::sharing::reusable(code, roots, super::sharing::Scope::Same)
        else {
            return Ok(None);
        };
        let Some((mut pooled, _, _)) =
            super::sharing::reusable(code, roots, super::sharing::Scope::Closed)
        else {
            return Ok(None);
        };
        let mut retries = 2;

        #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            self.ready(code@,types),self.frames.items@==old(self).frames.items@,
            Applications::candidate(code@,pooled@),retries>=0,
            retries==0 ==> forall |i:int| 0<=i<pooled@.len() ==> !#[trigger] pooled@[i],
            decreases retries))]
        loop {
            let mut recent = Applications::new(code.len(), sites, roots);
            let mut remaining = limit;
            let mut begin = 0;

            proof_decl! {
                let ghost p=Policy{code,types,mask:mask@,roots:roots as nat,budget:limit as nat};
                let ghost rules=p.rules(*old(self));
                assert(sharing::justified(code@,mask@));
                let ghost b:crate::specialize::Birth=Seq::new(roots as nat,|_|None);
                assert(self.frames.fresh(b,roots as nat));
                assert(recent.fits(self.frames,code@,0));
                assert(recent.marks(self.frames,pooled@));
                assert(self.frames.expanded(code@,mask@,b,0,0));
                reveal(Policy::rules);
                follow(rules,None,self.cut(0,limit as nat));
            }
            #[cfg_attr(verus_keep_ghost,verus_spec(invariant
            p.live(*old(self),*self,begin as int,remaining as nat),
            begin<self.frames.items@.len()<=u32::MAX,sites==sharing::limited(sharing::sites(code@)),
            recent.fits(self.frames,code@,begin as int),recent.marks(self.frames,pooled@),
            begin==0 ==> self.frames.items@.len()==roots && self.frames.targets@.len()==0,
            self.frames.items@.take(roots as int)==old(self).frames.items@,
            decreases u32::MAX+1-begin
        ))]
            loop {
                proof_decl! { let ghost prev=*self; let ghost a=self.cut(begin as int,remaining as nat); }
                let first = self.frames.targets.len();
                if let Expansion::Exhausted =
                    self.frames
                        .expand(code, begin, roots, &mask, limit, &mut recent, &pooled)
                {
                    proof_decl! { assert(begin!=0 || roots+limit>u32::MAX);reveal(Frames::prefix); assert(p.fits(self.frames)); assert(old(self).obstruction(*self,p)); }
                    return Ok(Some(Closure::Guarded));
                }
                proof_decl! {
                    reveal(sharing::limited);
                    self.frames.coverage(code@,roots as nat,mask@);
                }
                let d = Dispatch {
                    frames: &self.frames,
                    types,
                    code,
                };
                proof_decl! {
                    reveal(Frames::prefix);
                    assert(self.frames.items@.take(begin as int) =~= prev.frames.items@.take(begin as int));
                    assert(d.ready());
                    assert(self.frames.items@.take(roots as int) =~= prev.frames.items@.take(roots as int));
                }
                d.submit(&mut self.agenda, begin, first);
                proof_decl! {let ghost q=self.agenda;}
                self.rows.finish(&mut self.agenda, types);
                proof_decl! {let ghost w=self.rows;prev.rows.solved(w,d,a.begin,a.agenda,q);}
                let Some(left) = self.rows.register(&d, begin, remaining) else {
                    return Ok(Some(Closure::Guarded));
                };
                remaining = left;
                begin = self.frames.items.len();
                proof_decl! {
                    let ghost b=self.cut(begin as int,remaining as nat);
                    assert(p.wave(a,b,prev.rows,q,w,self.rows));
                    reveal(Policy::rules);
                    assert(p.fits(b.frames));
                    assert(p.next(a,b));
                    follow(rules,Some(a),b);
                    assert forall |k:u32,h:usize| k<begin && h<d.summary(k as int).callbacks@.len() implies #[trigger] p.covered(*self,k,h) by {
                        let at=p.slot(self.frames,k,h);
                        let r=Reader(InstanceId(k),h);
                        if k<a.begin {
                            assert(p.covered(prev,k,h));
                            assert(at==p.slot(prev.frames,k,h));
                            assert(w.listens(at,r));
                            assert(w.pending().contains(r) || prev.rows.at(at)==w.at(at));
                        } else {assert(self.rows.armed(&d,k,h));}
                        assert(self.rows.listens(at,r));
                    }
                }
                #[cfg_attr(verus_keep_ghost,verus_spec(invariant
                p.live(*old(self),*self,begin as int,remaining as nat),self.rows.can_take(),a.begin<begin,
                recent.fits(self.frames,code@,begin as int),recent.marks(self.frames,pooled@),
                self.frames.items@.take(roots as int)==old(self).frames.items@,
                self.frames.items@.len()==begin ==> self.agenda.size()==0 && self.frames.total(code@,roots as nat),
                self.frames.items@.len()==begin ==> recent.size()==begin,
                self.frames.items@.len()>begin ==> self.frames.items@.len()<=u32::MAX,
                decreases self.rows.jobs()
            ))]
                loop {
                    proof_decl! {let ghost old_state=*self;}
                    let next = self.rows.take();
                    proof_decl! {let ghost offered=self.rows;}
                    if let Some(reader) = next {
                        let calls = Dispatch {
                            frames: &self.frames,
                            code,
                            types,
                        };
                        if let Some((owner, j, target)) =
                            demand(&calls, &mut self.rows, begin, reader)
                        {
                            let key = (owner.0, j);
                            if self.frames.items.len() >= u32::MAX as usize
                                || self.frames.callbacks.len() == limit
                            {
                                return Ok(Some(Closure::Guarded));
                            }
                            let dst = self.frames.allocate(target);
                            self.frames.callbacks.insert(key, dst);
                            proof_decl! {
                                old_state.frames.append(self.frames,key,target,code@,mask@,roots as nat,begin as int);
                                assert(self.frames.items@.take(old_state.frames.items@.len() as int) =~= old_state.frames.items@);
                                assert(self.frames.items@.take(roots as int) =~= old_state.frames.items@.take(roots as int));
                                recent.extend(old_state.frames,self.frames,code@,begin as int);
                            }
                            let call = Dispatch {
                                frames: &self.frames,
                                types,
                                code,
                            }
                            .callback(owner, j, dst);
                            call.bind(&mut self.agenda, false);
                            proof_decl! {
                                let ghost from=old_state.cut(begin as int,remaining as nat);
                                let ghost to=self.cut(begin as int,remaining as nat);
                                assert(p.link(from,to,owner.0,j));
                                reveal(Policy::rules);
                                assert(p.fits(to.frames));
                                assert(p.next(from,to));
                                follow(rules,Some(from),to);
                                assert(self.frames.items@.take(begin as int) =~= old_state.frames.items@.take(begin as int));
                            }
                        }
                    }
                    proof_decl! {
                        assert forall |k:u32,h:usize| k<begin && h<p.dispatch(self.frames).summary(k as int).callbacks@.len() implies #[trigger] p.covered(*self,k,h) by {
                            assert(p.covered(old_state,k,h));
                            let a=p.slot(self.frames,k,h);
                            let o=InstanceId(k);
                            let r=Reader(o,h);
                            if !self.rows.pending().contains(r) && !self.frames.callbacks@.contains_key((k,h)) {
                                assert forall |t:TemplateId| t.0<code@.len() implies !#[trigger] self.rows.at(a).names(types,t) by {
                                    if self.rows.at(a).names(types,t) {
                                        assert(next==Some(r));
                                        assert(requested(&p.dispatch(old_state.frames),offered,begin,r,o,h,t));
                                    }
                                }
                            }
                        }
                        assert(p.live(*old(self),*self,begin as int,remaining as nat));
                    }
                    if next.is_none() {
                        break;
                    }
                }
                if self.frames.items.len() == begin {
                    break;
                }
            }
            let dispatch = Dispatch {
                frames: &self.frames,
                types,
                code,
            };
            proof_decl! {let ghost prior=self.rows;assert(p.live(*old(self),*self,begin as int,remaining as nat));}
            if self.rows.refine(&dispatch, &recent, &mut pooled) {
                proof_decl! {assert(retries>0);}
                self.frames.items.truncate(roots);
                self.frames.targets.clear();
                self.frames.callbacks = super::HashMap::default();
                self.rows = Transfer::default();
                proof_decl! {self.rows.begin(types);}
                self.agenda = Agenda::default();
                retries -= 1;
                if retries == 0 {
                    pooled = vec![false; code.len()];
                }
                continue;
            }
            proof_decl! {
                let ghost sealed=self.rows;
                assert forall |k:u32,h:usize| k<begin && h<dispatch.summary(k as int).callbacks@.len() implies #[trigger] p.covered(*self,k,h) by {
                    assert(p.covered(Kernel{frames:self.frames,agenda:self.agenda,rows:prior},k,h));
                }
                assert(p.live(*old(self),*self,begin as int,remaining as nat));
            }
            let plans = self.rows.plan(&dispatch, render)?;
            proof_decl! {
                if let Some(xs)=&plans {
                    reveal(Kernel::issued);
                    assert(old(self).issued::<I>(*self,p,sealed,xs@,remaining as nat));
                    assert(old(self).sealed::<I>(*self,code,types,xs@));
                } else {
                    let (i,j)=choose |i:u32,j:usize| #[trigger] sealed.stale(&dispatch,i,j);
                    assert(p.covered(Kernel{frames:self.frames,agenda:self.agenda,rows:sealed},i,j));
                    assert(self.rows.stale(&dispatch,i,j));
                    assert(old(self).obstruction(*self,p));
                }
            }
            return Ok(Some(match plans {
                Some(p) => Closure::Specialized(p),
                None => Closure::Guarded,
            }));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires old(rows).valid(d.types),old(rows).can_take(),d.frames.known(d.code@),begin<=d.frames.items@.len(),
        hash_map_inv(&d.frames.callbacks),forall |i:int| 0<=i<d.code@.len() ==> (#[trigger] d.code@[i]).defined(),
    ensures
        old(rows).steady(*final(rows)),final(rows).can_take(),final(rows).jobs()==old(rows).jobs(),final(rows).pending()==old(rows).pending(),
        out matches Some((o,j,t)) ==> requested(d,*old(rows),begin,reader,o,j,t),
        forall |o:InstanceId,j:usize,t:TemplateId| #[trigger] requested(d,*old(rows),begin,reader,o,j,t) ==> out==Some((o,j,t))
))]
fn demand(
    d: &Dispatch<'_>,
    rows: &mut Transfer,
    begin: usize,
    reader: Reader,
) -> Option<(InstanceId, usize, TemplateId)> {
    let Reader(owner, j) = reader;
    if owner.index() >= begin || d.frames.callbacks.contains_key(&(owner.0, j)) {
        return None;
    }
    let template = d.frames.items[owner.index()];
    let site = d.code[template.index()].callbacks.get(j)?;
    let slot = owner.local(site.arguments[0]);
    let target = rows.lookup(slot, d.types).template(d.types)?;
    if target.index() < d.code.len() {
        Some((owner, j, target))
    } else {
        None
    }
}
