use crate::intent::{Site, Token, decode};
use crate::structure::{Shape, Term, Tree, Value};
use crate::numbers::{Float, Integer, Numeric, Width, magnitude, unit};
use vstd::prelude::*;

verus! {

pub struct Cell {
    pub region: nat,
    pub identity: nat,
    pub domain: Option<Integer>,
}

pub struct Closure { pub pc: nat, pub cell: Cell }

pub enum Atom {
    Undefined,
    Null,
    Bool(bool),
    Text(Seq<u16>),
    Num(Numeric),
    Function(Closure),
    Alias(Cell),
    Token(Token),
    TypeError,
    RangeError,
}

pub type Data = Value<Atom>;
pub type Heap = Map<Cell, Atom>;

pub open spec fn big(i: int) -> Atom { Atom::Num(Numeric::Big(i)) }
pub open spec fn number(x: Float) -> Atom { Atom::Num(Numeric::Number(x)) }

impl Cell {
    pub open spec fn admits(self, a: Atom) -> bool {
        match (self.domain, a) {
            (None, _) => true,
            (Some(d), Atom::Num(Numeric::Big(i))) => d.width == Width::W64 && d.fits(i),
            (Some(d), Atom::Num(Numeric::Number(x))) => {
                let i = x.trunc();
                d.width != Width::W64 && d.fits(i)
                    && x == Float::Finite(i < 0, magnitude(i) * unit())
            },
            _ => false,
        }
    }

    pub open spec fn read(self, h: Heap) -> Atom {
        if h.contains_key(self) { h[self] } else { Atom::Undefined }
    }
}

pub open spec fn valid_heap(h: Heap) -> bool {
    forall |c: Cell| h.contains_key(c) ==> c.admits(#[trigger] h[c])
}

pub struct Job { pub call: Closure, pub arg: Data }
pub struct Signature { pub region: nat, pub arg: Shape, pub domain: Option<Integer> }
pub type Context = Seq<Signature>;

impl Closure {
    pub open spec fn accepts(self, ctx: Context, arg: Shape) -> bool {
        self.pc < ctx.len() && ctx[self.pc as int] == (Signature {
            region: self.cell.region, arg, domain: self.cell.domain,
        })
    }

    pub open spec fn bind(self, arg: Data) -> Job { Job { call: self, arg } }
}

impl Job {
    pub open spec fn valid(self, ctx: Context) -> bool {
        self.call.accepts(ctx, self.arg.shape())
    }

    pub open spec fn frame(self, heap: Heap) -> Data {
        let captured = Data::Atom(self.call.cell.read(heap));
        let tail = Data::Field(1, Box::new(captured), Box::new(Data::End));
        Data::Field(0, Box::new(self.arg), Box::new(tail))
    }
}

impl Signature {
    pub open spec fn frame(self) -> Shape {
        Shape::Field(0, Box::new(self.arg), Box::new(Shape::Field(1, Box::new(Shape::Atom), Box::new(Shape::End))))
    }
}

pub enum Dest { Local(nat), Closed(Closure) }

impl Dest {
    pub open spec fn close(self, c: Cell) -> Closure {
        match self { Self::Local(pc) => Closure { pc, cell: c }, Self::Closed(f) => f }
    }
}

pub struct Reaction { pub fulfilled: Closure, pub rejected: Closure }
pub type Wait = Seq<Reaction>;

pub open spec fn prepared(w: Wait, ctx: Context) -> bool {
    forall |i: int| #![trigger w[i]] 0 <= i < w.len() ==> {
        &&& w[i].fulfilled.accepts(ctx, Shape::Atom)
        &&& w[i].rejected.accepts(ctx, Shape::Atom)
    }
}

pub enum Event {
    Silent,
    Return(Data),
    Throw(Data),
    Request(nat, Data),
}

pub struct Write { pub place: Cell, pub value: Atom }

pub struct Effect {
    pub event: Event,
    pub now: Option<Job>,
    pub later: Option<Job>,
    pub request: Option<Wait>,
    pub write: Option<Write>,
}

pub open spec fn idle() -> Effect {
    Effect { event: Event::Silent, now: None, later: None, request: None, write: None }
}

pub open spec fn jump(c: Closure, arg: Data) -> Effect {
    Effect { now: Some(c.bind(arg)), ..idle() }
}

pub open spec fn raise(v: Data, handler: Option<Closure>) -> Effect {
    match handler {
        Some(f) => jump(f, v),
        None => Effect { event: Event::Throw(v), ..idle() },
    }
}

pub enum Arithmetic { Add, Sub, Mul, Div, LowByte }

impl Arithmetic {
    pub open spec fn apply(self, left: Atom, right: Atom) -> Result<Atom, Atom> {
        match (left, right) {
            (Atom::Num(Numeric::Big(x)), Atom::Num(Numeric::Big(y))) => match self {
                Self::Add => Ok(big(x + y)),
                Self::Sub => Ok(big(x - y)),
                Self::Mul => Ok(big(x * y)),
                Self::Div => if y == 0 { Err(Atom::RangeError) } else {
                    Ok(big(crate::numbers::signed((x < 0) != (y < 0), magnitude(x) / magnitude(y))))
                },
                Self::LowByte => Ok(big(x % 256)),
            },
            (Atom::Num(Numeric::Number(x)), Atom::Num(Numeric::Number(y))) => match self {
                Self::Add => Ok(number(x.add(y))),
                Self::Sub => Ok(number(x.add(y.negated()))),
                Self::Mul => Ok(number(x.mul(y))),
                Self::Div => Ok(number(x.div(y))),
                Self::LowByte => Ok(number(Float::from_integer(x.trunc() % 256))),
            },
            _ => Err(Atom::TypeError),
        }
    }
}

pub enum Action {
    Return,
    Decode(Site, Dest, Option<Closure>),
    Throw(Option<Closure>),
    Transfer(Dest),
    Invoke,
    Store(Dest),
    ThroughAlias(Dest),
    Compute(Arithmetic, Dest, Option<Closure>),
    Update(Arithmetic, Dest, Option<Closure>),
    Queue(Dest, Dest),
    Await(Dest),
    Request(Wait, Option<Dest>),
}

pub open spec fn store(c: Cell, v: Atom, next: Closure) -> Effect {
    Effect { write: Some(Write { place: c, value: v }), ..jump(next, Data::Atom(v)) }
}

impl Action {
    pub open spec fn resolve(self) -> Self {
        match self {
            Self::Decode(site, d, h) => Self::Decode(Site::explicit(site.resolve()), d, h),
            _ => self,
        }
    }

    pub proof fn resolution(self, c: Cell, h: Heap, v: Data, id: nat)
        ensures self.resolve().effect(c, h, v, id) == self.effect(c, h, v, id)
    {}

    pub open spec fn effect(self, c: Cell, heap: Heap, v: Data, id: nat) -> Effect {
        let error = raise(Data::Atom(Atom::TypeError), None);
        match self {
            Self::Return => Effect { event: Event::Return(v), ..idle() },
            Self::Decode(site, d, h) => match v {
                Data::Atom(Atom::Token(raw)) => match decode(site.resolve(), raw) {
                    Some(n) => jump(d.close(c), Data::Atom(Atom::Num(n))),
                    None => raise(Data::Atom(Atom::TypeError), h),
                },
                _ => raise(Data::Atom(Atom::TypeError), h),
            },
            Self::Throw(handler) => raise(v, handler),
            Self::Transfer(d) => jump(d.close(c), v),
            Self::Invoke => match v {
                Data::Field(_, f, arg) => match *f {
                    Data::Atom(Atom::Function(k)) => jump(k, *arg),
                    _ => error,
                },
                _ => error,
            },
            Self::Store(d) => match v {
                Data::Atom(x) => store(c, x, d.close(c)),
                _ => error,
            },
            Self::ThroughAlias(d) => match v {
                Data::Field(_, place, value) => match (*place, *value) {
                    (Data::Atom(Atom::Alias(a)), Data::Atom(x)) => store(a, x, d.close(c)),
                    _ => error,
                },
                _ => error,
            },
            Self::Compute(op, d, h) | Self::Update(op, d, h) => match v {
                Data::Atom(y) => match op.apply(c.read(heap), y) {
                    Ok(x) => if self is Update { store(c, x, d.close(c)) }
                        else { jump(d.close(c), Data::Atom(x)) },
                    Err(e) => raise(Data::Atom(e), h),
                },
                _ => error,
            },
            Self::Queue(job, d) => Effect {
                later: Some(job.close(c).bind(v)), ..jump(d.close(c), v)
            },
            Self::Await(k) => Effect { later: Some(k.close(c).bind(v)), ..idle() },
            Self::Request(w, d) => Effect {
                event: Event::Request(id, v), request: Some(w),
                now: match d { Some(k) => Some(k.close(c).bind(v)), None => None },
                ..idle()
            },
        }
    }
}

// Pointwise typing of a transfer, without reference to a target, a queue or a history.
pub open spec fn links(e: Effect, ctx: Context, regions: nat) -> bool {
    &&& e.now matches Some(j) ==> j.valid(ctx)
    &&& e.later matches Some(j) ==> j.valid(ctx)
    &&& e.request matches Some(w) ==> prepared(w, ctx)
    &&& e.write matches Some(w) ==> w.place.region < regions && w.place.admits(w.value)
}

pub struct Block<E> { pub operand: E, pub action: Action }
pub struct Header {
    pub signatures: Context,
    pub initial: Job,
    pub exports: Seq<Closure>,
    pub regions: nat,
}
pub struct Program<E> { pub header: Header, pub code: Seq<Block<E>> }
pub type Source = Program<Term<Atom>>;
pub type Mir = Program<Tree<Atom>>;

pub open spec fn typed_block(p: Source, i: int) -> bool {
    let b = p.code[i];
    let ctx = p.header.signatures;
    &&& b.operand.typed(ctx[i].frame())
    &&& forall |j: Job, h: Heap, id: nat|
        j.call.pc == i && j.valid(ctx) && valid_heap(h) ==>
        links(#[trigger] b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), id), ctx, p.header.regions)
}

pub open spec fn interface(h: Header) -> bool {
    &&& h.initial.valid(h.signatures)
    &&& forall |i: int| 0 <= i < h.exports.len() ==> {
        let c = #[trigger] h.exports[i];
        c.pc < h.signatures.len() && c.accepts(h.signatures, h.signatures[c.pc as int].arg)
    }
}

pub open spec fn typed(p: Source) -> bool {
    let hdr = p.header;
    &&& hdr.signatures.len() == p.code.len()
    &&& interface(hdr)
    &&& forall |i: int| 0 <= i < p.code.len() ==> #[trigger] typed_block(p, i)
}

pub open spec fn lower(p: Source) -> Mir {
    Program { header: p.header, code: Seq::new(p.code.len(), |i: int| Block {
        operand: p.code[i].operand.specialize(p.header.signatures[i].frame()),
        action: p.code[i].action.resolve(),
    }) }
}

pub open spec fn source_effect(p: Source, j: Job, heap: Heap, id: nat) -> Effect {
    let b = p.code[j.call.pc as int];
    b.action.effect(j.call.cell, heap, b.operand.eval(j.frame(heap)), id)
}

pub open spec fn target_effect(m: Mir, j: Job, heap: Heap, id: nat) -> Effect {
    let b = m.code[j.call.pc as int];
    b.action.effect(j.call.cell, heap, b.operand.run(j.frame(heap)), id)
}

pub proof fn block_lowering(p: Source, j: Job, h: Heap, id: nat)
    requires typed(p), j.valid(p.header.signatures), valid_heap(h)
    ensures
        j.call.pc < lower(p).code.len(),
        source_effect(p, j, h, id) == target_effect(lower(p), j, h, id),
        links(source_effect(p, j, h, id), p.header.signatures, p.header.regions)
{
    let i = j.call.pc as int;
    assert(typed_block(p, i));
    reveal_with_fuel(Value::<_>::shape, 3);
    assert(j.frame(h).shape() == p.header.signatures[i].frame());
    crate::structure::specialize(p.code[i].operand, j.frame(h));
    p.code[i].action.resolution(j.call.cell, h, p.code[i].operand.eval(j.frame(h)), id);
}

pub open spec fn well_formed(m: Mir) -> bool {
    let ctx = m.header.signatures;
    &&& interface(m.header)
    &&& m.code.len() == ctx.len()
    &&& forall |i: int| 0 <= i < m.code.len() ==>
        (#[trigger] m.code[i]).operand.check(ctx[i].frame()) is Some
    &&& forall |j: Job, h: Heap, id: nat| j.valid(ctx) && valid_heap(h) ==>
        links(#[trigger] target_effect(m, j, h, id), ctx, m.header.regions)
}

pub proof fn typed_lowering(p: Source)
    requires typed(p)
    ensures well_formed(lower(p))
{
    let m = lower(p);
    let ctx = m.header.signatures;
    assert forall |i: int| 0 <= i < m.code.len() implies
        (#[trigger] m.code[i]).operand.check(ctx[i].frame()) is Some by {
        assert(typed_block(p, i));
        crate::structure::check_specialization(p.code[i].operand, ctx[i].frame());
    }
    assert forall |j: Job, h: Heap, id: nat| j.valid(ctx) && valid_heap(h) implies
        links(#[trigger] target_effect(m, j, h, id), ctx, m.header.regions) by {
        block_lowering(p, j, h, id);
    }
}

}
