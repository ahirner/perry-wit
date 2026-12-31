verus! {
pub open spec fn step(fields: Seq<Position>, tail: u32, i: int, e: Event) -> Option<u32> {
    if i < fields.len() &&
        (e is Hole && fields[i].required != 0 ||
         e is End && exists |j:int| i <= j < fields.len() && #[trigger] fields[j].required != 0)
    { None } else { Some(if i < fields.len() { fields[i].schema } else { tail }) }
}
// A caller can observe failure, length, membership and every present value.
// A missing slot is distinct from a present value such as undefined.
type Input = Seq<Option<int>>;
type Decode = spec_fn(u32, int) -> Option<int>;
type Fields = Seq<Position>;

spec fn declared(f: Fields, tail: u32, x: Input, d: Decode) -> bool {
    &&& forall |i:int| 0 <= i < f.len() && #[trigger] f[i].required != 0 ==> i < x.len() && x[i] is Some
    &&& forall |i:int| 0 <= i < x.len() && #[trigger] x[i] is Some ==>
        d(if i < f.len() { f[i].schema } else { tail }, x[i]->0) is Some
}

spec fn reads(f: Fields, tail: u32, i: int, slots: bool) -> u32 {
    if slots { f[i].schema } else { step(f,tail,i,Event::Item)->0 }
}
spec fn succeeds(f: Fields, tail: u32, x: Input, d: Decode, slots: bool) -> bool {
    &&& slots || step(f,tail,x.len() as int,Event::End) is Some
    &&& forall |i:int| 0 <= i < x.len() ==> match #[trigger] x[i] {
        Some(v) => d(reads(f,tail,i,slots),v) is Some,
        None => !slots && step(f,tail,i,Event::Hole) is Some,
    }
}
spec fn agrees(f: Fields, tail: u32, x: Input, d: Decode, slots: bool) -> bool {
    &&& succeeds(f,tail,x,d,slots) == declared(f,tail,x,d)
    &&& (if slots { f.len() } else { x.len() }) == x.len()
    &&& forall |i:int| 0 <= i < x.len() ==> match #[trigger] x[i] {
        None => !slots,
        Some(v) => d(reads(f,tail,i,slots),v) == d(if i < f.len() { f[i].schema } else { tail },v),
    }
}

proof fn independent(f: Fields, tail: u32, x: Input, d: Decode)
    ensures
        agrees(f,tail,x,d,false),
        x.len() == f.len() && (forall |i:int| 0 <= i < x.len() ==> (#[trigger] x[i]) is Some)
            ==> agrees(f,tail,x,d,true),
{
    if succeeds(f,tail,x,d,false) {
        assert forall |i:int| 0 <= i < f.len() && #[trigger] f[i].required != 0 implies i < x.len() && x[i] is Some by {
            if i < x.len() { assert(x[i] is Some); }
        }
    }
}
}
