use super::numbers::{Integer, Numeric, Float, Width};
use super::language::*;
use super::jobs::*;
use vstd::prelude::*;

verus! {

pub enum Family { Number, BigInt }

pub enum Carrier {
    I32 { signed: bool, family: Family },
    F32,
    I64 { signed: bool, family: Family },
    F64,
    General,
}
pub type Layout = Seq<Carrier>;

pub enum Word {
    Integer { bits: int, kind: Integer, family: Family },
    Float(Float),
    General(Atom),
}

impl Word {
    pub open spec fn decode(self) -> Atom {
        match self {
            Self::General(x) => x,
            Self::Float(x) => number(x),
            Self::Integer { bits, kind, family } => {
                let v = if kind.signed && bits >= kind.modulus() / 2 {
                    bits - kind.modulus()
                } else { bits };
                if family is BigInt { big(v) } else { number(Float::from_integer(v)) }
            },
        }
    }
}

pub open spec fn bits(d: Integer, v: int, family: Family) -> Word {
    Word::Integer { bits: v % d.modulus(), kind: d, family }
}

pub proof fn round_trip(d: Integer, v: int)
    requires d.fits(v)
    ensures bits(d, v, Family::BigInt).decode() == big(v),
        bits(d, v, Family::Number).decode() == number(Float::from_integer(v))
{
    let m = d.modulus();
    assert(m > 0);
    if v >= 0 {
        vstd::arithmetic::div_mod::lemma_small_mod(v as nat, m as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((v + m) as nat, m as nat);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(v, m);
    }
}

impl Carrier {
    pub open spec fn rank(self) -> nat {
        match self {
            Self::I32 { .. } => 0, Self::F32 => 1,
            Self::I64 { .. } => 2, Self::F64 => 3,
            Self::General => 4,
        }
    }

    pub open spec fn encode(self, v: Atom) -> Option<Word> {
        match (self, v) {
            (Self::General, _) => Some(Word::General(v)),
            (Self::F64, Atom::Num(Numeric::Number(x))) => Some(Word::Float(x)),
            (Self::F32, Atom::Num(Numeric::Number(x))) => Some(Word::Float(x.narrow())),
            (Self::I32 { signed, family }, Atom::Num(n)) |
            (Self::I64 { signed, family }, Atom::Num(n)) => {
                let kind = Integer { signed, width: if self is I32 { Width::W32 } else { Width::W64 } };
                match (family, n) {
                    (Family::Number, Numeric::Number(x)) => Some(bits(kind, x.trunc(), family)),
                    (Family::BigInt, Numeric::Big(i)) => Some(bits(kind, i, family)),
                    _ => None,
                }
            },
            _ => None,
        }
    }
}

pub open spec fn general(n: nat) -> Layout { Seq::new(n, |_: int| Carrier::General) }

pub open spec fn pack(store: Store, layout: Layout, e: Effect) -> Option<Effect> {
    match e.write {
        None => Some(e),
        Some(w) => {
            let c = w.place.address(store);
            let next = e.after(store);
            let r = c.binding(next).region;
            if !c.live(next) || r >= layout.len() { None } else {
                match layout[r as int].encode(w.value) {
                    None => None,
                    Some(word) => Some(Effect { write: Some(Write { value: word.decode(), ..w }), ..e }),
                }
            }
        },
    }
}

pub proof fn pack_initializer(store: Store, l: Layout, e: Effect, b: Binding, v: Atom, word: Word)
    requires
        e.write == Some(Write { place: Place::Fresh(b), value: v }),
        b.region < l.len(),
        l[b.region as int].encode(v) == Some(word)
    ensures pack(store, l, e) == Some(Effect {
        write: Some(Write { place: Place::Fresh(b), value: word.decode() }), ..e
    })
{
    assert(store.push(b)[store.len() as int] == b);
}

// The current continuation goes before existing jobs. Scheduled work goes after them.
pub open spec fn dispatch(s: State, e: Effect) -> State {
    let head = match e.now { Some(j) => seq![j], None => Seq::empty() };
    let tail = match e.later { Some(j) => seq![j], None => Seq::empty() };
    State { ready: head + s.ready.skip(1) + tail, ..commit(s, e) }
}

pub proof fn dispatch_order(s: State, e: Effect)
    requires s.ready.len() > 0
    ensures dispatch(s, e) == commit(s, e)
{
    let a = dispatch(s, e).ready;
    let b = commit(s, e).ready;
    let rest = s.ready.skip(1);
    fifo(s.ready, e);
    assert(a =~= b) by {
        assert forall |i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            let j = i - (e.now is Some) as int;
            if 0 <= j < rest.len() { assert(rest[j] == s.ready[j + 1]); }
        }
    }
}

pub open spec fn mir_step(m: Mir, s: State, x: Input) -> Step {
    match x {
        Input::Call(i, v) => (Event::Silent, State {
            ready: seq![m.header.exports[i as int].bind(v)], ..s
        }),
        Input::Invoke(f) => (Event::Silent, State {
            ready: seq![f.bind(Data::Atom(Atom::Undefined))], ..s
        }),
        Input::Run => {
            let e = target_effect(m, s.ready[0], s.heap, s.issued, s.store);
            (e.event, commit(s, e))
        },
        Input::Complete(id, ok, v) => (Event::Silent, settle(s, id, ok, v)),
    }
}

pub open spec fn target(m: Mir, l: Layout, s: State, x: Input) -> Option<Step> {
    match x {
        Input::Call(..) | Input::Invoke(_) => Some(mir_step(m, s, x)),
        Input::Run => {
            let e = target_effect(m, s.ready[0], s.heap, s.issued, s.store);
            match pack(s.store, l, e) {
                Some(out) => Some((out.event, dispatch(s, out))),
                None => None,
            }
        },
        Input::Complete(..) => Some(mir_step(m, s, x)),
    }
}

pub proof fn faithful_step(m: Mir, s: State, x: Input)
    requires well_formed(m), valid(s, m.header.signatures), legal(m.header, s, x)
    ensures target(m, general(m.header.regions), s, x) == Some(mir_step(m, s, x)),
        valid(mir_step(m, s, x).1, m.header.signatures)
{
    let ctx = m.header.signatures;
    match x {
        Input::Run => {
            let j = s.ready[0];
            let n = m.header.regions;
            assert(j.valid(ctx.at(s.store)));
            let e = target_effect(m, j, s.heap, s.issued, s.store);
            assert(links(e, ctx.at(s.store), n));
            if let Some(w) = e.write {
                let c = w.place.address(s.store);
                assert(general(n)[c.binding(e.after(s.store)).region as int] == Carrier::General);
                if let Place::Fresh(b) = w.place {
                    assert(e.after(s.store)[s.store.len() as int] == b);
                    pack_initializer(s.store, general(n), e, b, w.value, Word::General(w.value));
                }
            }
            assert(pack(s.store, general(n), e) == Some(e));
            dispatch_order(s, e);
            preserves(s, e, ctx, n);
        },
        Input::Call(i, v) => {
            let f = m.header.exports[i as int];
            crate::allocation::retain(f, v.shape(), ctx, s.store);
            assert(mir_step(m, s, x).1.ready[0] == f.bind(v));
        },
        Input::Invoke(f) => {
            assert(mir_step(m, s, x).1.ready[0] == f.bind(Data::Atom(Atom::Undefined)));
        },
        Input::Complete(id, ok, v) => host_order(s, ctx, id, ok, v),
    }
}

pub proof fn mixed_representation(c: Carrier, i: int, x: Float)
    ensures
        (c.encode(big(i)) is Some && c.encode(number(x)) is Some) <==> c == Carrier::General
{}

}
