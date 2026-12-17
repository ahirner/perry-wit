use super::{
    Argument, ArgumentDomain, Contract, Delta, Demand, Fact, Port, ResultDomain, ValueState,
};
#[cfg(verus_keep_ghost)]
use crate::coverage::costed;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as OperandModel;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as SummaryModel;
#[cfg(not(verus_keep_ghost))]
use std::cmp::Eq as Coordinate;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::Structural as Coordinate, prelude::*};

use crate::scan::{Comparisons, Position, Scan};

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(super) struct Costs {
    scores: Comparisons,
    attempts: Scan,
    tests: Scan,
    positions: Scan,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Signature {
    pub(super) args: Vec<ArgumentDomain>,
    pub(super) results: Vec<ResultDomain>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ContextKey<F> {
    pub(super) function: F,
    pub(super) signature: Signature,
    pub(super) specialize: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==score(a@,b@), out<=a.len()+b.len(),
        final(bill).rows==old(bill).rows,
        final(bill).fields.probes()==old(bill).fields.probes()+shorter(a@.len(),b@.len()),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn mismatches<T: Copy + PartialEq + Coordinate>(a: &[T], b: &[T], bill: &mut Comparisons) -> usize {
    let n = a.len().min(b.len());
    let extra = a.len().max(b.len()) - n;
    let mut count = extra;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=n,
            count==extra+differences(a@,b@,i as nat), count<=extra+i,
            bill.fields.traversed(old(bill).fields,i as nat),
        decreases n-i,
    ))]
    while i < n {
        let (left, right) = bill.fields.pair(a, b, i);
        if left != right {
            count += 1;
        }
        i += 1;
    }
    count
}

impl Signature {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.sized(),other.sized(),
        ensures out==self.loss(*other),out==0 <==> self.same(*other),
            final(bill).rows==old(bill).rows,
            final(bill).fields.probes()==old(bill).fields.probes()+self.inspections(*other),
    ))]
    fn distance(&self, other: &Self, bill: &mut Comparisons) -> usize {
        proof! {self.identity(*other);}
        mismatches(&self.args, &other.args, bill) + mismatches(&self.results, &other.results, bill)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires initial@.sized(),self.sized(),
            initial@.moves(next@,delta), initial@.loss(*self)==distance,
        ensures out==next@.loss(*self),out==0 <==> next@.same(*self),
    ))]
    fn adjust(
        &self,
        distance: usize,
        delta: Delta,
        #[cfg(verus_keep_ghost)] initial: Ghost<Signature>,
        #[cfg(verus_keep_ghost)] next: Ghost<Signature>,
    ) -> usize {
        proof! {
            next@.identity(*self);
            match delta {
                Delta::Input(i,_,z)=>difference_change(initial@.args@,self.args@,i as int,z,shorter(initial@.args@.len(),self.args@.len())),
                Delta::Output(i,_,z)=>difference_change(initial@.results@,self.results@,i as int,z,shorter(initial@.results@.len(),self.results@.len())),
            }
        }
        let (was, now) = match delta {
            Delta::Input(position, old, new) => {
                let wanted = self.args.get(position);
                (wanted == Some(&old), wanted == Some(&new))
            }
            Delta::Output(position, old, new) => {
                let wanted = self.results.get(position);
                (wanted == Some(&old), wanted == Some(&new))
            }
        };
        match (was, now) {
            (true, false) => distance + 1,
            (false, true) => distance - 1,
            _ => distance,
        }
    }
}

pub(super) trait Operands: OperandModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.snapshot().inputs.len()))]
    fn input_count(&self) -> usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.snapshot().outputs.len()))]
    fn output_count(&self) -> usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires i.offset()<self.snapshot().inputs.len(),
        ensures out==self.snapshot().inputs[i.offset() as int].1,
    ))]
    fn state(&self, i: Position) -> ValueState;
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires i.offset()<self.snapshot().inputs.len(),
        ensures out==self.snapshot().inputs[i.offset() as int],
    ))]
    fn argument(&self, i: Position) -> (Argument, ValueState);
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires i.offset()<self.snapshot().outputs.len(),
        ensures out==self.snapshot().outputs[i.offset() as int],
    ))]
    fn demand(&self, i: Position) -> Demand;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires call.snapshot().ready(start as int),
    ensures out.is_none() <==> call.snapshot().complete(),
        out.is_some() ==> start<=out.unwrap()<call.snapshot().inputs.len() && call.snapshot().ready(out.unwrap() as int),
        final(tests).probes()==old(tests).probes()-start+match out {
            Some(i)=>i+1, None=>call.snapshot().inputs.len() as int,
        },
))]
fn missing<S: Operands>(call: &S, start: usize, tests: &mut Scan) -> Option<usize> {
    let n = call.input_count();
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n==call.snapshot().inputs.len(),start<=i<=n, call.snapshot().ready(i as int),
            tests.probes()==old(tests).probes()+i-start,
        decreases n-i,
    ))]
    while i < n {
        if call.state(tests.at(i)).facts().domain == Fact::Bottom {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires call.snapshot().complete(),call.snapshot().valid(),
    ensures call.snapshot().offers(contract,out),out.sized(),
        costed() ==> final(positions).probes()==old(positions).probes()+call.snapshot().inputs.len()+call.snapshot().outputs.len(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn signature<S: Operands>(call: &S, contract: Contract<'_>, positions: &mut Scan) -> Signature {
    let n = call.input_count();
    let mut args = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant args@.len()<=n,
            forall|i:int| 0<=i<args@.len() ==> call.snapshot().accepts(contract,i,#[trigger] args@[i]),
            costed() ==> positions.probes()==old(positions).probes()+args@.len(),
        decreases n-args.len(),
    ))]
    while args.len() < n {
        let i = args.len();
        let (kind, state) = call.argument(positions.at(i));
        args.push(contract.input(i, kind, state));
    }
    let m = call.output_count();
    let mut results = Vec::with_capacity(m);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant results@.len()<=m,
            forall|i:int| 0<=i<results@.len() ==> #[trigger] results@[i]==contract.requires_result(i as usize,call.snapshot().outputs[i]),
            costed() ==> positions.probes()==old(positions).probes()+call.snapshot().inputs.len()+results@.len(),
        decreases m-results.len(),
    ))]
    while results.len() < m {
        let i = results.len();
        results.push(contract.output(i, call.demand(positions.at(i))));
    }
    Signature { args, results }
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(super) struct Family {
    scan: Comparisons,
    pub(super) precise: Vec<usize>,
    pub(super) summary: Option<usize>,
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Status {
    Waiting(usize),
    Current(usize),
    Stale(usize),
}

/// One mismatch count per inspected signature. New units append to the family.
/// A value change adjusts just its coordinate in each count.
pub(super) struct Binding {
    work: Costs,
    status: Status,
    distances: Vec<usize>,
}

#[cfg(not(verus_keep_ghost))]
impl Default for Binding {
    fn default() -> Self {
        Self {
            work: Costs::default(),
            status: Status::Waiting(0),
            distances: Vec::new(),
        }
    }
}

impl Binding {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.selected()))]
    pub(super) fn child(&self) -> Option<usize> {
        match self.status {
            Status::Current(child) | Status::Stale(child) => Some(child),
            Status::Waiting(_) => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires initial@.sized(),initial@.moves(next@,delta),available(units@,keys@),
            scores(old(self).distances@,initial@,units@,keys@),
            old(self).status is Waiting ==> old(self).distances@.len()==0,
        ensures final(self).selected()==old(self).selected(),
            old(self).selected().is_some() ==> final(self).status is Stale,
            old(self).status is Waiting ==> *final(self)==*old(self),
            final(self).distances@.len()==old(self).distances@.len(),
            scores(final(self).distances@,next@,units@,keys@),
            final(self).work.scores.rows.probes()==old(self).work.scores.rows.probes()+old(self).distances@.len(),
            final(self).work.scores.fields==old(self).work.scores.fields,
            final(self).work.tests==old(self).work.tests,final(self).work.positions==old(self).work.positions, final(self).work.attempts==old(self).work.attempts,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn observe<F>(
        &mut self,
        units: &[usize],
        keys: &[ContextKey<F>],
        delta: Delta,
        #[cfg(verus_keep_ghost)] initial: Ghost<Signature>,
        #[cfg(verus_keep_ghost)] next: Ghost<Signature>,
    ) {
        let Some(child) = self.child() else { return };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=self.distances@.len(),
                self.status==old(self).status,
                self.distances@.len()==old(self).distances@.len(),
                self.work.scores.rows.traversed(old(self).work.scores.rows,i as nat),self.work.scores.fields==old(self).work.scores.fields,
                forall|j:int| 0<=j<self.distances@.len() ==> #[trigger] self.distances@[j]==
                    if j<i {next@.loss(keys@[units@[j] as int].signature)} else {old(self).distances@[j] as nat},
            decreases self.distances.len()-i,
        ))]
        while i < self.distances.len() {
            let unit = *self.work.scores.rows.read(units, i);
            self.distances[i] = keys[unit].signature.adjust(
                self.distances[i],
                delta,
                #[cfg(verus_keep_ghost)]
                initial,
                #[cfg(verus_keep_ghost)]
                next,
            );
            i += 1;
        }
        self.status = Status::Stale(child);
    }
}

// Precise calls retain scores for later position changes. A shared summary
// is selected once, so its scan needs no stored scores.
#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires q@.sized(),available(units@,keys@),scores(old(distances)@,q@,units@,keys@),
        if let Some(s)=proposal {q@.same(*s)} else {old(distances)@.len()==units@.len()},
    ensures scores(final(distances)@,q@,units@,keys@),
        CACHE ==> final(distances)@.len()==units@.len(),
        if let Some(id)=out {exact(q@,units@,keys@,id) && units@.contains(id)}
        else {forall|id:usize| !#[trigger] exact(q@,units@,keys@,id)},
        first(q@,units@,keys@,units@.len() as int,out),
        old(bill).rows.probes()<=final(bill).rows.probes()<=old(bill).rows.probes()+units@.len(),
        old(bill).fields.probes()<=final(bill).fields.probes()<=old(bill).fields.probes()+
            (units@.len()-old(distances)@.len())*q@.arity(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn matching<F, const CACHE: bool>(
    units: &[usize],
    keys: &[ContextKey<F>],
    proposal: Option<&Signature>,
    distances: &mut Vec<usize>,
    #[cfg(verus_keep_ghost)] q: Ghost<Signature>,
    bill: &mut Comparisons,
) -> Option<usize> {
    let mut matched = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant inspected(q@,units@,keys@,distances@,i as int,old(distances)@.len() as int,matched,CACHE,*old(bill),*bill),
        decreases units.len()-i,
    ))]
    while i < units.len() && (matched.is_none() || CACHE && distances.len() < units.len()) {
        let id = *bill.rows.read(units, i);
        let score = if let Some(&known) = distances.get(i) {
            proof! {q@.identity(keys@[id as int].signature);}
            known
        } else {
            let candidate = &keys[id].signature;
            proof! {
                let j=i-old(distances)@.len();
                let n=q@.arity();
                assert((j+1)*n==j*n+n) by(nonlinear_arith);
                assert(q@.inspections(*candidate)<=n);
            }
            let loss = proposal?.distance(candidate, bill);
            if CACHE {
                distances.push(loss);
            }
            loss
        };
        if matched.is_none() && score == 0 {
            matched = Some(id);
        }
        i += 1;
    }
    proof! {
        let start=old(distances)@.len();
        vstd::arithmetic::mul::lemma_mul_inequality(if i>start {i-start}else{0},units@.len()-start,q@.arity() as int);
    }
    matched
}

pub(super) trait Summary: SummaryModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=> ensures out==self.fallback(results as nat)))]
    fn summary(&self, results: usize) -> Signature;
}

pub(super) struct Admission {
    pub(super) id: usize,
    pub(super) added: Option<Signature>,
    pub(super) summarized: bool,
}

impl Family {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).can_grow(keys@,limit,proposal,source),
        ensures old(self).admission(*final(self),keys@,limit,proposal,source.fallback(proposal.results@.len()),out),
    ))]
    pub(super) fn admit<F, S: Summary>(
        &mut self,
        keys: &[ContextKey<F>],
        limit: usize,
        proposal: Signature,
        source: &S,
    ) -> Admission {
        let fresh = keys.len();
        if self.precise.len() < limit {
            proof! {
                if self.precise@.contains(fresh) {
                    let i=choose|i:int| 0<=i<self.precise@.len() && self.precise@[i]==fresh;
                    assert(self.precise@[i]<keys.len());
                }
            }
            self.precise.push(fresh);
            return Admission {
                id: fresh,
                added: Some(proposal),
                summarized: false,
            };
        }
        let summary = source.summary(proposal.results.len());
        if let Some(id) = matching::<_, false>(
            &self.precise,
            keys,
            Some(&summary),
            &mut Vec::new(),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(summary)),
            &mut self.scan,
        ) {
            self.summary = Some(id);
            return Admission {
                id,
                added: None,
                summarized: true,
            };
        }
        self.summary = Some(fresh);
        Admission {
            id: fresh,
            added: Some(summary),
            summarized: true,
        }
    }
}

impl Binding {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).can_select(call.snapshot(),contract,q@,*old(family),keys@,limit,source),
        ensures old(self).resolved(*final(self),call.snapshot(),q@,*old(family),*final(family),keys@,limit,
                    source.fallback(call.snapshot().outputs.len()),out),
            costed() ==> selection_cost(*old(self),*final(self),call.snapshot(),*old(family),*final(family),out),
    ))]
    pub(super) fn resolve<T: Operands, S: Summary, F>(
        &mut self,
        call: &T,
        contract: Contract<'_>,
        family: &mut Family,
        keys: &[ContextKey<F>],
        limit: usize,
        source: &S,
        #[cfg(verus_keep_ghost)] q: Ghost<Signature>,
    ) -> Option<Admission> {
        if matches!(self.status, Status::Current(_)) {
            return None;
        }
        let incomplete = match self.status {
            Status::Waiting(start) => missing(call, start, &mut self.work.tests),
            _ => None,
        };
        if let Some(position) = incomplete {
            self.status = Status::Waiting(position);
            return None;
        }
        let proposed = if self.distances.len() < self.work.attempts.extent(&family.precise) {
            let key = signature(call, contract, &mut self.work.positions);
            proof! {call.snapshot().unique(contract,key,q@);}
            Some(key)
        } else {
            None
        };
        let matched = matching::<_, true>(
            &family.precise,
            keys,
            proposed.as_ref(),
            &mut self.distances,
            #[cfg(verus_keep_ghost)]
            q,
            &mut self.work.scores,
        );
        proof! {
            let added=self.distances@.len()-old(self).distances@.len();
            let width=call.snapshot().inputs.len()+call.snapshot().outputs.len();
            assert(old(self).work.scores.fields.probes()<=self.work.scores.fields.probes()<=old(self).work.scores.fields.probes()+added*width);
        }
        let admission = match (matched, family.summary) {
            (Some(id), _) | (None, Some(id)) => Admission {
                id,
                added: None,
                summarized: matched.is_none(),
            },
            (None, None) => {
                let key = match proposed {
                    Some(key) => key,
                    None => signature(call, contract, &mut self.work.positions),
                };
                proof! {call.snapshot().unique(contract,key,q@);}
                family.admit(keys, limit, key, source)
            }
        };
        self.status = Status::Current(admission.id);
        Some(admission)
    }
}

impl Binding {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires event@.active(*old(self),port,contract,before,after,*family,keys@),
        ensures event@.applied(*old(self),*final(self),port,contract,before,after,*family,keys@,out),
    ))]
    pub(super) fn refresh<F>(
        &mut self,
        port: Port,
        contract: Contract<'_>,
        before: ValueState,
        after: ValueState,
        family: &Family,
        keys: &[ContextKey<F>],
        #[cfg(verus_keep_ghost)] event: Ghost<Revision>,
    ) -> Option<(usize, Demand)> {
        let change = port.change(contract, before, after);
        proof! {
            let e=event@;
            e.prior.retains(e.next,port,before,after,e.prior.inputs.len() as int);
            e.prior.revision(e.next,port,contract,before,after,e.old,e.new,change);
        }
        if let Some(delta) = change {
            self.observe(
                &family.precise,
                keys,
                delta,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(event@.old)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(event@.new)),
            );
        }
        proof! {event@.preserved(*old(self),*self,contract,*family,keys@,old(self).work,self.work);}
        match port {
            Port::Output(i) if before.demand() != after.demand() => Some((i, after.demand())),
            _ => None,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as LinkModel;

pub(super) trait Links: LinkModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).usage()==old(self).usage(),
            final(self).notices()==old(self).notices().push(Notice::Retire(child)),
    ))]
    fn retire(&mut self, child: usize);

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).usage()==old(self).usage(),
            final(self).notices()==old(self).notices().push(Notice::Listen(child)),
    ))]
    fn listen(&mut self, child: usize);

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires position<old(self).usage().len(),
        ensures final(self).usage()==old(self).usage(),
            final(self).notices()==old(self).notices().push(Notice::Submit(child,position,old(self).usage()[position as int])),
    ))]
    fn submit(&mut self, child: usize, position: usize);

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).usage()==old(self).usage(),
            final(self).notices()==old(self).notices().push(Notice::Revisit(position)),
    ))]
    fn revisit(&mut self, position: usize);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires admissible(prior,next),results==old(links).usage().len(),
    ensures rewired(old(links),final(links),prior,next,first,arguments as nat),
))]
pub(super) fn rewire<L: Links>(
    links: &mut L,
    prior: Option<usize>,
    next: Option<usize>,
    first: bool,
    arguments: usize,
    results: usize,
) {
    let changed = match next {
        Some(child) if prior != next => Some(child),
        _ => None,
    };
    if let Some(child) = changed {
        if let Some(prev) = prior {
            links.retire(prev);
        }
        links.listen(child);
        proof! {assert(links.notices() =~= old(links).notices()+subscriptions(prior,child));}
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=results==links.usage().len(),links.usage()==old(links).usage(),
                links.notices()==old(links).notices()+subscriptions(prior,child)+requests(links.usage(),child).take(i as int),
            decreases results-i,
        ))]
        while i < results {
            proof! {
                let r=requests(links.usage(),child);
                assert(links.notices().push(Notice::Submit(child,i,links.usage()[i as int]))
                    =~= old(links).notices()+subscriptions(prior,child)+r.take(i+1));
            }
            links.submit(child, i);
            i += 1;
        }
    }
    proof! {
        let extra=if prior==next {seq![]} else {subscriptions(prior,next.unwrap())+requests(links.usage(),next.unwrap())};
        assert(links.notices() =~= old(links).notices()+extra);
        assert(extra.len()<=if prior==next {0nat}else{2+links.usage().len()});
    }
    if first || changed.is_some() {
        proof_decl! { let ghost earlier=links.notices(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=arguments,links.usage()==old(links).usage(),links.notices()==earlier+inputs(i as nat),
            decreases arguments-i,
        ))]
        while i < arguments {
            proof! {assert(links.notices().push(Notice::Revisit(i)) =~= earlier+inputs((i+1) as nat));}
            links.revisit(i);
            i += 1;
        }
    }
}
