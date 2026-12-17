use vstd::prelude::*;

verus! {
#[cfg(semantics_only)]
pub(crate) open spec fn costed()->bool {false}
#[cfg(not(semantics_only))]
pub(crate) open spec fn costed()->bool {true}

// Full coverage at the independently derived cardinality is a bijection.
pub(crate) proof fn bijection<T>(required:Set<T>, trace:Seq<T>)
    requires required.len()==trace.len(), required.subset_of(trace.to_set()),
    ensures trace.no_duplicates(), trace.to_set()==required,
{
    let seen=trace.to_set();
    trace.lemma_cardinality_of_set();
    vstd::set_lib::lemma_len_subset(required,seen);
    trace.lemma_no_dup_set_cardinality();
    vstd::set_lib::lemma_subset_equality(required,seen);
}

pub open spec fn add<T>(s:Seq<T>, x:T)->Seq<T> {
    if s.contains(x) {s} else {s.push(x)}
}

// Retain the first position of every observable result, even if several
// premises have the same image. A projection may hide a premise entirely.
pub open spec fn accumulate<S,T>(order:Seq<T>,input:Seq<S>,observe:spec_fn(S)->Option<T>)->Seq<T>
    decreases input.len(),
{
    if input.len()==0 {order} else {
        let prev=accumulate(order,input.drop_last(),observe);
        match observe(input.last()) {Some(v)=>add(prev,v),None=>prev}
    }
}

pub proof fn accumulated<S,T>(start:Seq<T>,s:Seq<S>,f:spec_fn(S)->Option<T>)
    ensures
        forall|w:T| #[trigger] accumulate(start,s,f).to_set().contains(w) <==>
            start.to_set().contains(w) || (exists|k:S| #[trigger] s.to_set().contains(k) && f(k)==Some(w)),
        start.no_duplicates() ==> accumulate(start,s,f).no_duplicates(),
        accumulate(start,s,f).len()<=start.len()+s.len(),
    decreases s.len(),
{
    if s.len()==0 {assert(s.to_set() =~= Set::empty());return;}
    let p=s.drop_last();
    let k=s.last();
    let r=accumulate(start,p,f);
    accumulated(start,p,f);
    assert(p.push(k) =~= s);
    inserted(p,k,s);
    if let Some(x)=f(k) {inserted(r,x,add(r,x));}
    assert forall|w:T| #[trigger] accumulate(start,s,f).to_set().contains(w) <==>
        start.to_set().contains(w) || (exists|a:S| #[trigger] s.to_set().contains(a) && f(a)==Some(w)) by {
        if exists|a:S| #[trigger] p.to_set().contains(a) && f(a)==Some(w) {
            let a=choose|a:S| #[trigger] p.to_set().contains(a) && f(a)==Some(w);
            assert(s.to_set().contains(a));
        }
        if exists|a:S| #[trigger] s.to_set().contains(a) && f(a)==Some(w) {
            let a=choose|a:S| #[trigger] s.to_set().contains(a) && f(a)==Some(w);
            if a!=k {assert(p.to_set().contains(a));}
        }
        assert(s.to_set().contains(k));
        assert(r.to_set().contains(w)==(start.to_set().contains(w) ||
            exists|a:S| #[trigger] p.to_set().contains(a) && f(a)==Some(w)));
    }
}

pub(crate) proof fn inserted<T>(s: Seq<T>, v: T, r: Seq<T>)
    requires r == s.push(v) || (s.contains(v) && r == s),
    ensures r.to_set() == s.to_set().insert(v),
        s.no_duplicates() && !s.contains(v) ==> r.no_duplicates(),
{
    if s.contains(v) && r==s {assert(r.to_set() =~= s.to_set().insert(v));}
    else {
        s.lemma_push_to_set_commute(v);
        if s.no_duplicates() && !s.contains(v) {
            s.unique_seq_to_set();
            assert(!s.to_set().contains(v));
            r.lemma_no_dup_set_cardinality();
        }
    }
}
}
