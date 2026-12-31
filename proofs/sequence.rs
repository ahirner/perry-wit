verus! {
type Input = Seq<Option<int>>;
type Decode = spec_fn(u32, int) -> Option<int>;
type Fields = Seq<u32>;

// Expand a rest element to fill the gap between the prefix and suffix.
// A zero descriptor rejects the position.
pub open spec fn declared(f: Fields, b: Bounds, i: int, n: int) -> u32 {
    if i < b.rest || b.rest >= f.len() {
        if i < f.len() { f[i] } else { 0 }
    } else if i >= n || i < b.rest + n + 1 - f.len() { f[b.rest as int] }
    else { f[i + f.len() - n] }
}

pub open spec fn step(f: Fields, b: Bounds, i: int, n: int, e: Event) -> u32 {
    match e {
        Event::End => if i >= b.required && (b.rest < f.len() || i <= f.len()) { 1 } else { 0 },
        Event::Hole if i < b.required => 0,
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
            None => i >= b.required,
        }
    }
}

spec fn agrees(f: Fields, b: Bounds, x: Input, d: Decode, slots: bool, n:int) -> bool {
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
        Some(v) => d(read(i),v) == d(declared(f,b,i,len),v),
        None => !slots,
    }
}

proof fn independent(f: Fields, b: Bounds, x: Input, d: Decode)
    ensures
        agrees(f,b,x,d,false,x.len() as int),
        b.rest + 1 >= f.len() ==> agrees(f,b,x,d,false,0),
        b.rest == f.len() && b.required == f.len() ==> agrees(f,b,x,d,true,0),
{}
}
