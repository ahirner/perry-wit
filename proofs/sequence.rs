verus! {
type Input = Seq<Option<int>>;
type Decode = spec_fn(u32, int) -> Option<int>;
type Fields = Seq<Position>;

// A zero tail closes the tuple. Required positions depend on the declaration,
// even when their value type admits undefined.
spec fn declared(f: Fields, tail: u32, x: Input, d: Decode) -> bool {
    &&& tail != 0 || x.len() <= f.len()
    &&& forall |i:int| 0 <= i < f.len() && #[trigger] f[i].required != 0 ==> i < x.len() && x[i] is Some
    &&& forall |i:int| 0 <= i < x.len() && #[trigger] x[i] is Some ==>
        d(if i < f.len() { f[i].schema } else { tail }, x[i]->0) is Some
}

pub open spec fn step(f: Fields, tail: u32, i: int, e: Event) -> Option<u32> {
    if i >= f.len() {
        if tail != 0 { Some(tail) }
        else if e is End && i == f.len() { Some(1) }
        else { None }
    } else if e is Hole && f[i].required != 0 ||
        e is End && exists |j:int| i <= j < f.len() && #[trigger] f[j].required != 0 {
        None
    } else { Some(f[i].schema) }
}

spec fn reads(f: Fields, tail: u32, i: int, slots: bool) -> u32 {
    if slots { f[i].schema } else { step(f,tail,i,Event::Item)->0 }
}
spec fn succeeds(f: Fields, tail: u32, x: Input, d: Decode, slots: bool) -> bool {
    &&& if slots { x.len() == f.len() } else { step(f,tail,x.len() as int,Event::End) is Some }
    &&& forall |i:int| 0 <= i < x.len() ==> match #[trigger] x[i] {
        Some(v) => d(reads(f,tail,i,slots),v) is Some,
        None => !slots && step(f,tail,i,Event::Hole) is Some,
    }
}
spec fn agrees(f: Fields, tail: u32, x: Input, d: Decode, slots: bool) -> bool {
    &&& succeeds(f,tail,x,d,slots) == declared(f,tail,x,d)
    &&& succeeds(f,tail,x,d,slots) ==> {
        &&& (if slots { f.len() } else { x.len() }) == x.len()
        &&& forall |i:int| 0 <= i < x.len() ==> match #[trigger] x[i] {
            None => !slots,
            Some(v) => d(reads(f,tail,i,slots),v) == d(if i < f.len() { f[i].schema } else { tail },v),
        }
    }
}

proof fn independent(f: Fields, tail: u32, x: Input, d: Decode)
    ensures
        agrees(f,tail,x,d,false),
        tail == 0 && (forall |i:int| 0 <= i < f.len() ==> #[trigger] f[i].required != 0)
            ==> agrees(f,tail,x,d,true),
{
    if succeeds(f,tail,x,d,false) {
        assert forall |i:int| 0 <= i < f.len() && #[trigger] f[i].required != 0 implies i < x.len() && x[i] is Some by {
            if i < x.len() { assert(x[i] is Some); }
        }
    }
    if declared(f,tail,x,d) && x.len() < f.len() {
        assert(f[x.len() as int].required == 0);
    }
}
}
