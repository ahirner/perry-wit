use super::language::*;
use super::jobs::*;
use super::physical::*;
use vstd::prelude::*;

verus! {

pub type History = Seq<Input>;
pub type Machine = spec_fn(State, Input) -> Option<Step>;

pub open spec fn guest(p: Source) -> Machine {
    |s: State, x: Input| Some(source(p, s, x))
}

pub open spec fn compiled(m: Mir, l: Layout) -> Machine {
    |s: State, x: Input| target(m, l, s, x)
}

#[verifier::opaque]
pub open spec fn replay(h: Header, run: Machine, xs: History) -> Option<Step>
    decreases xs.len()
{
    if xs.len() == 0 { Some((Event::Silent, initial(h))) }
    else {
        match replay(h, run, xs.drop_last()) {
            Some((_, s)) if legal(h, s, xs.last()) => run(s, xs.last()),
            _ => None,
        }
    }
}

pub open spec fn seen(h: Header, a: Step, b: Step) -> bool {
    &&& a.0 == b.0
    &&& status(a.1) == status(b.1)
    &&& a.1.pending.dom() == b.1.pending.dom()
    &&& valid(b.1, h.signatures)
}

pub open spec fn agrees(p: Source, l: Layout, xs: History) -> bool {
    let a = replay(p.header, guest(p), xs);
    let b = replay(p.header, compiled(lower(p), l), xs);
    a matches Some(s) ==> b matches Some(t) && seen(p.header, s, t)
}

pub open spec fn eligible(p: Source, l: Layout) -> bool {
    l.len() == p.header.regions && forall |xs: History| #[trigger] agrees(p, l, xs)
}

pub proof fn history(p: Source, xs: History)
    requires typed(p)
    ensures
        replay(p.header, guest(p), xs) matches Some((_, s)) ==> valid(s, p.header.signatures),
        replay(p.header, guest(p), xs) ==
            replay(p.header, compiled(lower(p), general(p.header.regions)), xs)
    decreases xs.len()
{
    reveal(replay);
    let h = p.header;
    if xs.len() == 0 { start(p); }
    else {
        let prefix = xs.drop_last();
        history(p, prefix);
        if let Some((_, s)) = replay(h, guest(p), prefix) {
            if legal(h, s, xs.last()) {
                preservation(p, s, xs.last());
                faithful_step(p, s, xs.last());
            }
        }
    }
}

pub proof fn inhabited(p: Source)
    requires typed(p)
    ensures eligible(p, general(p.header.regions))
{
    assert forall |xs: History| #[trigger] agrees(p, general(p.header.regions), xs) by {
        history(p, xs);
    }
}

pub proof fn continuation(p: Source, l: Layout, xs: History, a: Step, x: Input)
    requires
        typed(p), eligible(p, l), replay(p.header, guest(p), xs) == Some(a),
        legal(p.header, a.1, x)
    ensures
        replay(p.header, compiled(lower(p), l), xs) matches Some(b) && legal(p.header, b.1, x),
        replay(p.header, compiled(lower(p), l), xs.push(x)) matches Some(t)
            && seen(p.header, source(p, a.1, x), t)
{
    let h = p.header;
    reveal(replay);
    let more = xs.push(x);
    assert(agrees(p, l, xs));
    assert(more.drop_last() =~= xs);
    assert(more.last() == x);
    assert(replay(h, guest(p), more) == Some(source(p, a.1, x)));
    assert(agrees(p, l, more));
}

pub proof fn same_protocol(p: Source, l: Layout, xs: History, input: Input)
    requires typed(p), eligible(p, l)
    ensures ({
        let a = replay(p.header, guest(p), xs);
        let b = replay(p.header, compiled(lower(p), l), xs);
        &&& a is Some <==> b is Some
        &&& a matches Some(s) ==> b matches Some(t)
            && (legal(p.header, s.1, input) <==> legal(p.header, t.1, input))
    })
    decreases xs.len()
{
    assert(agrees(p, l, xs));
    reveal(replay);
    if xs.len() > 0 {
        same_protocol(p, l, xs.drop_last(), xs.last());
        assert(agrees(p, l, xs.drop_last()));
    }
}

pub open spec fn trace(h: Header, run: Machine, xs: History) -> Seq<Option<(Event, Status)>> {
    Seq::new(xs.len() + 1, |i: int| match replay(h, run, xs.take(i)) {
        Some((e, s)) => Some((e, status(s))),
        None => None,
    })
}

pub proof fn all_prefixes(p: Source, l: Layout, xs: History)
    requires typed(p), eligible(p, l)
    ensures trace(p.header, guest(p), xs) == trace(p.header, compiled(lower(p), l), xs)
{
    let a = trace(p.header, guest(p), xs);
    let b = trace(p.header, compiled(lower(p), l), xs);
    assert forall |i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        same_protocol(p, l, xs.take(i), Input::Run);
        assert(agrees(p, l, xs.take(i)));
    }
    assert(a =~= b);
}

}
