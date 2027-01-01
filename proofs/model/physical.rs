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

pub open spec fn pack(layout: Layout, e: Effect) -> Option<Effect> {
    match e.write {
        None => Some(e),
        Some(w) => {
            let r = w.place.region;
            if r >= layout.len() { None } else {
                match layout[r as int].encode(w.value) {
                    None => None,
                    Some(word) => Some(Effect { write: Some(Write { value: word.decode(), ..w }), ..e }),
                }
            }
        },
    }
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

pub open spec fn target(m: Mir, l: Layout, s: State, x: Input) -> Option<Step> {
    match x {
        Input::Call(i, v) => Some((Event::Silent, State {
            ready: seq![m.header.exports[i as int].bind(v)], ..s
        })),
        Input::Run => {
            let e = target_effect(m, s.ready[0], s.heap, s.issued);
            match pack(l, e) {
                Some(out) => Some((out.event, dispatch(s, out))),
                None => None,
            }
        },
        Input::Complete(id, ok, v) => Some((Event::Silent, settle(s, id, ok, v))),
    }
}

pub proof fn faithful_step(p: Source, s: State, x: Input)
    requires typed(p), valid(s, p.header.signatures), legal(p.header, s, x)
    ensures target(lower(p), general(p.header.regions), s, x) == Some(source(p, s, x))
{
    if x is Run {
        let j = s.ready[0];
        let n = p.header.regions;
        assert(j.valid(p.header.signatures));
        block_lowering(p, j, s.heap, s.issued);
        let e = source_effect(p, j, s.heap, s.issued);
        if let Some(w) = e.write {
            assert(general(n)[w.place.region as int] == Carrier::General);
        }
        assert(pack(general(n), e) == Some(e));
        dispatch_order(s, e);
    }
}

pub proof fn mixed_representation(c: Carrier, i: int, x: Float)
    ensures
        (c.encode(big(i)) is Some && c.encode(number(x)) is Some) <==> c == Carrier::General
{}

}
