verus! {
type Input = Seq<Option<int>>;
use crate::native::{Member, preserves};
type Decode = spec_fn(u32, int) -> Option<Member>;
type Fields = Seq<u32>;

// Expand a rest element to fill the gap between the prefix and suffix.
// A zero descriptor rejects the position.
pub open spec fn declared(f: Fields, b: Bounds, i: int, n: int) -> u32 {
    if i < b.rest || b.rest >= f.len() {
        if i < f.len() { f[i] } else { 0 }
    } else if i >= n || i < b.rest + n + 1 - f.len() { f[b.rest as int] }
    else { f[i + f.len() - n] }
}

// A rest moves the required suffix to the end of the actual input.
pub open spec fn required(f: Fields, b: Bounds, i: int, n: int) -> bool {
    let tail = if b.rest < f.len() { f.len() - b.rest - 1 } else { 0 };
    i + tail < b.required || b.rest <= i < n && n - i <= tail
}

pub open spec fn step(f: Fields, b: Bounds, i: int, n: int, e: Event) -> u32 {
    match e {
        Event::End => if i >= b.required && (b.rest < f.len() || i <= f.len()) { 1 } else { 0 },
        Event::Hole if required(f,b,i,n) => 0,
        _ => declared(f,b,i,n),
    }
}

spec fn accepts(f: Fields, b: Bounds, x: Input, d: Decode) -> bool {
    &&& b.required <= x.len()
    &&& b.rest < f.len() || x.len() <= f.len()
    &&& forall |i:int| 0 <= i < x.len() ==> {
        let c = declared(f,b,i,x.len() as int);
        c != 0 && match #[trigger] x[i] {
            Some(v) => d(c,v) is Some,
            None => !required(f,b,i,x.len() as int),
        }
    }
}

// Descriptor addresses may differ. Only the logical results of the
// individual field decoders agree before choosing a carrier.
spec fn same_schema(f: Fields, d: Decode, g: Fields, e: Decode) -> bool {
    &&& f.len() == g.len()
    &&& forall |i:int| 0 <= i < f.len() ==> ((#[trigger] f[i] == 0) == (#[trigger] g[i] == 0))
    &&& forall |i:int,v:int| 0 <= i < f.len() && f[i] != 0 ==> #[trigger] d(f[i],v) == #[trigger] e(g[i],v)
}

spec fn agrees(f: Fields, b: Bounds, x: Input, d: Decode, g: Fields, e: Decode, slots: bool, n:int) -> bool {
    let len = x.len() as int;
    let read = |i:int| if slots { g[i] } else { step(g,b,i,n,Event::Item) };
    let success = (if slots { len == g.len() } else { step(g,b,len,n,Event::End) != 0 })
        && forall |i:int| 0 <= i < len ==> match #[trigger] x[i] {
            Some(v) => read(i) != 0 && e(read(i),v) is Some,
            None => !slots && step(g,b,i,n,Event::Hole) != 0,
        };
    &&& success == accepts(f,b,x,d)
    &&& success ==> (if slots { g.len() } else { x.len() }) == len
    &&& success ==> forall |i:int| 0 <= i < len ==> match #[trigger] x[i] {
        Some(v) => preserves(e(read(i),v),d(declared(f,b,i,len),v)),
        None => !slots,
    }
}

proof fn independent(f: Fields, b: Bounds, x: Input, d: Decode, g: Fields, e: Decode)
    ensures
        same_schema(f,d,f,d),
        same_schema(f,d,g,e) ==> {
            &&& agrees(f,b,x,d,g,e,false,x.len() as int)
            &&& b.rest + 1 >= f.len() ==> agrees(f,b,x,d,g,e,false,0)
            &&& b.rest == f.len() && b.required == f.len() ==> agrees(f,b,x,d,g,e,true,0)
        },
{ crate::native::union_readback(); }
}
