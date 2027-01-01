verus! {
type Input = Seq<Option<int>>;
use crate::native::{Member, preserves};
type Decode = spec_fn(u32, int) -> Option<Member>;
type Fields = Seq<u32>;

pub open spec fn reads_marker(detail: u32, target: Repr, a: crate::Absent) -> bool {
    a.bits(empty_repr(detail)) matches Some(word) && a.stored(target, word.payload())
}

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

// A slot owns its validator. The array owns the representation read by consumers.
spec fn agrees(f: Fields, b: Bounds, x: Input, d: Decode, target: Repr, slots: bool, n:int) -> bool {
    let len = x.len() as int;
    let read = |i:int| if slots { f[i] } else { step(f,b,i,n,Event::Item) };
    let success = (if slots { len == f.len() } else { step(f,b,len,n,Event::End) != 0 })
        && forall |i:int| 0 <= i < len ==> match #[trigger] x[i] {
            Some(v) => read(i) != 0 && d(read(i),v) is Some,
            None => !slots && step(f,b,i,n,Event::Hole) != 0,
        };
    &&& success == accepts(f,b,x,d)
    &&& success ==> (if slots { f.len() } else { x.len() }) == len
    &&& success ==> forall |i:int| 0 <= i < len ==> match #[trigger] x[i] {
        Some(v) => {
            let actual = d(read(i),v);
            &&& preserves(actual, d(declared(f,b,i,len),v))
            &&& match actual {
                Some(Member::Absent(a)) if !(target is Integer) => reads_marker(empty_detail(target), target, a),
                _ => true,
            }
        },
        None => !slots,
    }
}

proof fn independent(f: Fields, b: Bounds, x: Input, d: Decode, target: Repr)
    ensures
        agrees(f,b,x,d,target,false,x.len() as int),
        b.rest + 1 >= f.len() ==> agrees(f,b,x,d,target,false,0),
        b.rest == f.len() && b.required == f.len() ==> agrees(f,b,x,d,target,true,0),
{ crate::native::union_readback(); }
}
