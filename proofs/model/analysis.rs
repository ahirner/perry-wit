use crate::histories::{History, guest, replay};
use crate::jobs::*;
use crate::language::*;
use crate::logical::{Logical, atoms, refine};
use crate::numbers::{Integer, Numeric, Width};
use crate::physical::{Carrier, Family, round_trip};
use vstd::prelude::*;

verus! {

// A collection of local facts denotes a predicate on the concrete scheduler state.
pub type Invariant = spec_fn(State) -> bool;

pub open spec fn inductive(p: Source, holds: Invariant) -> bool {
    &&& holds(initial(p.header))
    &&& forall |s: State, x: Input| valid(s, p.header.signatures) && holds(s)
        && legal(p.header, s, x) ==> #[trigger] holds(source(p, s, x).1)
}

pub proof fn reachable(p: Source, holds: Invariant, xs: History)
    requires typed(p), inductive(p, holds)
    ensures replay(p.header, guest(p), xs) matches Some((_, s)) ==>
        valid(s, p.header.signatures) && holds(s)
    decreases xs.len()
{
    reveal(crate::simulation::execute);
    if xs.len() == 0 { start(p); }
    else {
        let pre = xs.drop_last();
        reachable(p, holds, pre);
        if let Some((_, s)) = replay(p.header, guest(p), pre) {
            if legal(p.header, s, xs.last()) {
                preservation(p, s, xs.last());
                assert(holds(source(p, s, xs.last()).1));
            }
        }
    }
}

pub struct Interval { pub lo: int, pub hi: int }

impl Interval {
    pub open spec fn singleton(i: int) -> Self { Self { lo: i, hi: i } }

    pub open spec fn gamma(self) -> Logical<Atom> {
        atoms(|a: Atom| a matches Atom::Num(Numeric::Big(x)) && self.lo <= x <= self.hi)
    }

    pub open spec fn hull(self, other: Self) -> Self {
        Self {
            lo: if self.lo <= other.lo { self.lo } else { other.lo },
            hi: if self.hi >= other.hi { self.hi } else { other.hi },
        }
    }

    pub open spec fn plus(self, other: Self) -> Self {
        Self { lo: self.lo + other.lo, hi: self.hi + other.hi }
    }

    pub open spec fn below(self, n: int) -> Self {
        Self { hi: if self.hi < n { self.hi } else { n - 1 }, ..self }
    }

    pub proof fn sound(self, other: Self, n: int, a: Atom, b: Atom)
        ensures
            self.gamma().contains(Data::Atom(a)) || other.gamma().contains(Data::Atom(a))
                ==> self.hull(other).gamma().contains(Data::Atom(a)),
            self.gamma().contains(Data::Atom(a)) && other.gamma().contains(Data::Atom(b))
                ==> (Arithmetic::Add.apply(a, b) matches Ok(v)
                    && self.plus(other).gamma().contains(Data::Atom(v))),
            self.below(n).gamma().contains(Data::Atom(a)) <==>
                refine(self.gamma(), |v: Data| v matches Data::Atom(Atom::Num(Numeric::Big(x))) && x < n)
                    .contains(Data::Atom(a))
    {}

    pub open spec fn fits_u32(self) -> bool { 0 <= self.lo && self.hi < 4294967296 }

    pub proof fn specialize(self, v: Atom)
        requires self.fits_u32(), self.gamma().contains(Data::Atom(v))
        ensures (Carrier::I32 { signed: false, family: Family::BigInt }).encode(v)
            matches Some(word) && word.decode() == v
    {
        if let Atom::Num(Numeric::Big(x)) = v {
            round_trip(Integer { signed: false, width: Width::W32 }, x);
        }
    }

    pub open spec fn covers(self, c: Cell) -> Invariant {
        |s: State| s.heap.contains_key(c) ==> self.gamma().contains(Data::Atom(c.read(s.heap)))
    }

    pub proof fn writes(self, p: Source, c: Cell)
        requires
            forall |j: Job, heap: Heap, id: nat, live: Store| extends(p.header.signatures.store, live)
                && j.valid(p.header.signatures.at(live)) && valid_heap(heap, live)
                ==> (#[trigger] source_effect(p, j, heap, id, live).write matches Some(w)
                    ==> w.place.address(live) == c ==> self.gamma().contains(Data::Atom(w.value)))
        ensures inductive(p, self.covers(c))
    {
        let holds = self.covers(c);
        assert forall |s: State, x: Input| valid(s, p.header.signatures) && holds(s)
            && legal(p.header, s, x) implies #[trigger] holds(source(p, s, x).1) by {
            if x is Run {
                assert(s.ready[0].valid(p.header.signatures.at(s.store)));
                let e = source_effect(p, s.ready[0], s.heap, s.issued, s.store);
                if let Some(w) = e.write {
                    if w.place.address(s.store) == c { assert(self.gamma().contains(Data::Atom(w.value))); }
                }
            }
        }
    }
}

}
