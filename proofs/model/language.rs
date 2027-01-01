use crate::intent::{Site, Token, decode};
use crate::structure::{Shape, Term, Tree, Value};
use crate::numbers::{Float, Integer, Numeric, Width, magnitude, unit};
use crate::logical::{Logical, atoms};
use vstd::prelude::*;

verus! {

pub struct Cell { pub identity: nat }
pub struct Binding { pub region: nat, pub domain: Logical<Atom> }
pub type Store = Seq<Binding>;

pub open spec fn extends(base: Store, live: Store) -> bool {
    &&& base.len() <= live.len()
    &&& forall |i: int| 0 <= i < base.len() ==> #[trigger] live[i] == base[i]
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

pub open spec fn integer(d: Integer) -> Logical<Atom> {
    atoms(|a: Atom| match a {
        Atom::Num(Numeric::Big(i)) => d.width == Width::W64 && d.fits(i),
        Atom::Num(Numeric::Number(x)) => {
            let i = x.trunc();
            d.width != Width::W64 && d.fits(i)
                && x == Float::Finite(i < 0, magnitude(i) * unit())
        },
        _ => false,
    })
}

impl Cell {
    pub open spec fn live(self, store: Store) -> bool { self.identity < store.len() }

    pub open spec fn binding(self, store: Store) -> Binding { store[self.identity as int] }

    pub open spec fn admits(self, store: Store, a: Atom) -> bool {
        self.live(store) && self.binding(store).domain.contains(Data::Atom(a))
    }

    pub open spec fn read(self, h: Heap) -> Atom {
        if h.contains_key(self) { h[self] } else { Atom::Undefined }
    }
}

pub open spec fn valid_heap(h: Heap, store: Store) -> bool {
    forall |c: Cell| h.contains_key(c) ==> c.admits(store, #[trigger] h[c])
}

pub struct Job { pub call: Closure, pub arg: Data }
pub struct Signature { pub capture: Binding, pub arg: Shape }
pub struct Context { pub code: Seq<Signature>, pub store: Store }

impl Context {
    pub open spec fn at(self, store: Store) -> Self { Self { store, ..self } }
}

impl Closure {
    pub open spec fn accepts(self, ctx: Context, arg: Shape) -> bool {
        self.cell.live(ctx.store) && self.pc < ctx.code.len()
            && ctx.code[self.pc as int] == (Signature { capture: self.cell.binding(ctx.store), arg })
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
    Publish(Closure),
    Throw(Data),
    Request(nat, Data),
}

pub enum Place { Existing(Cell), Fresh(Binding) }

impl Place {
    pub open spec fn address(self, store: Store) -> Cell {
        match self {
            Self::Existing(c) => c,
            Self::Fresh(_) => crate::allocation::fresh(store),
        }
    }

    pub open spec fn extend(self, store: Store) -> Store {
        match self {
            Self::Existing(_) => store,
            Self::Fresh(b) => store.push(b),
        }
    }
}

pub struct Write { pub place: Place, pub value: Atom }

pub struct Effect {
    pub event: Event,
    pub now: Option<Job>,
    pub later: Option<Job>,
    pub request: Option<Wait>,
    pub write: Option<Write>,
}

impl Effect {
    pub open spec fn after(self, store: Store) -> Store {
        match self.write { Some(w) => w.place.extend(store), None => store }
    }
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
    Enter(Binding, nat),
    Publish(nat),
    Store(Dest),
    ThroughAlias(Dest),
    Compute(Arithmetic, Dest, Option<Closure>),
    Update(Arithmetic, Dest, Option<Closure>),
    Queue(Dest, Dest),
    Await(Dest),
    Request(Wait, Option<Dest>),
}

pub open spec fn store(c: Cell, v: Atom, next: Closure) -> Effect {
    Effect { write: Some(Write { place: Place::Existing(c), value: v }), ..jump(next, Data::Atom(v)) }
}

impl Action {
    pub open spec fn resolve(self) -> Self {
        match self {
            Self::Decode(site, d, h) => Self::Decode(Site::explicit(site.resolve()), d, h),
            _ => self,
        }
    }

    pub proof fn resolution(self, c: Cell, h: Heap, v: Data, id: nat, live: Store)
        ensures self.resolve().effect(c, h, v, id, live) == self.effect(c, h, v, id, live)
    {}

    pub open spec fn effect(self, c: Cell, heap: Heap, v: Data, id: nat, live: Store) -> Effect {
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
            Self::Enter(binding, pc) => match v {
                Data::Atom(value) => Effect {
                    write: Some(Write { place: Place::Fresh(binding), value }),
                    ..jump(Closure { pc, cell: crate::allocation::fresh(live) }, v)
                },
                _ => error,
            },
            Self::Publish(pc) => Effect { event: Event::Publish(Closure { pc, cell: c }), ..idle() },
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
    let next = ctx.at(e.after(ctx.store));
    &&& e.now matches Some(j) ==> j.valid(next)
    &&& e.later matches Some(j) ==> j.valid(next)
    &&& e.request matches Some(w) ==> prepared(w, next)
    &&& e.event matches Event::Publish(f) ==> f.accepts(next, Shape::Atom)
    &&& e.write matches Some(w) ==> {
        let c = w.place.address(ctx.store);
        c.admits(next.store, w.value) && c.binding(next.store).region < regions
    }
}

pub struct Block<E> { pub operand: E, pub action: Action }
pub struct Host {
    pub arguments: spec_fn(nat) -> Logical<Atom>,
    pub results: spec_fn(bool) -> ISet<Atom>,
    pub aliases: Set<Cell>,
}

impl Host {
    pub open spec fn allowed(self, store: Store, v: Data) -> bool
        decreases v
    {
        match v {
            Data::Atom(Atom::Alias(c)) => self.aliases.contains(c) && c.live(store),
            Data::Atom(Atom::Function(_) | Atom::Token(_)) => false,
            Data::Field(_, x, tail) => self.allowed(store, *x) && self.allowed(store, *tail),
            Data::Named(_, x) | Data::Variant(_, x) => self.allowed(store, *x),
            _ => true,
        }
    }
}

pub struct Header {
    pub host: Host,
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
    &&& b.operand.typed(ctx.code[i].frame())
    &&& forall |j: Job, h: Heap, id: nat, live: Store|
        j.call.pc == i && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) ==>
        links(#[trigger] b.action.effect(j.call.cell, h, b.operand.eval(j.frame(h)), id, live),
            ctx.at(live), p.header.regions)
}

pub open spec fn argument(h: Header, i: nat, v: Data) -> bool {
    &&& i < h.exports.len()
    &&& h.exports[i as int].accepts(h.signatures, v.shape())
    &&& (h.host.arguments)(i).contains(v)
    &&& h.host.allowed(h.signatures.store, v)
}

pub open spec fn completion(h: Header, ok: bool, v: Atom) -> bool {
    (h.host.results)(ok).contains(v) && h.host.allowed(h.signatures.store, Data::Atom(v))
}

pub open spec fn assigned(store: Store, regions: nat) -> bool {
    forall |i: int| 0 <= i < store.len() ==> (#[trigger] store[i]).region < regions
}

pub open spec fn interface(h: Header) -> bool {
    &&& h.initial.valid(h.signatures)
    &&& assigned(h.signatures.store, h.regions)
    &&& forall |i: nat| i < h.exports.len() ==> #[trigger] callable_export(h, i)
    &&& exists |ok: bool, v: Atom| #[trigger] completion(h, ok, v)
}

pub open spec fn callable_export(h: Header, i: nat) -> bool {
    exists |v: Data| #[trigger] argument(h, i, v)
}

pub open spec fn typed(p: Source) -> bool {
    let hdr = p.header;
    &&& hdr.signatures.code.len() == p.code.len()
    &&& interface(hdr)
    &&& forall |i: int| 0 <= i < p.code.len() ==> #[trigger] typed_block(p, i)
}

pub open spec fn lower(p: Source) -> Mir {
    Program { header: p.header, code: Seq::new(p.code.len(), |i: int| Block {
        operand: p.code[i].operand.specialize(p.header.signatures.code[i].frame()),
        action: p.code[i].action.resolve(),
    }) }
}

pub open spec fn source_effect(p: Source, j: Job, heap: Heap, id: nat, live: Store) -> Effect {
    let b = p.code[j.call.pc as int];
    b.action.effect(j.call.cell, heap, b.operand.eval(j.frame(heap)), id, live)
}

pub open spec fn target_effect(m: Mir, j: Job, heap: Heap, id: nat, live: Store) -> Effect {
    let b = m.code[j.call.pc as int];
    b.action.effect(j.call.cell, heap, b.operand.run(j.frame(heap)), id, live)
}

pub proof fn block_lowering(p: Source, j: Job, h: Heap, id: nat, live: Store)
    requires typed(p), extends(p.header.signatures.store, live),
        j.valid(p.header.signatures.at(live)), valid_heap(h, live)
    ensures
        j.call.pc < lower(p).code.len(),
        source_effect(p, j, h, id, live) == target_effect(lower(p), j, h, id, live),
        links(source_effect(p, j, h, id, live), p.header.signatures.at(live), p.header.regions)
{
    let i = j.call.pc as int;
    assert(typed_block(p, i));
    reveal_with_fuel(Value::<_>::shape, 3);
    assert(j.frame(h).shape() == p.header.signatures.code[i].frame());
    crate::structure::specialize(p.code[i].operand, j.frame(h));
    p.code[i].action.resolution(j.call.cell, h, p.code[i].operand.eval(j.frame(h)), id, live);
}

pub open spec fn well_formed(m: Mir) -> bool {
    let ctx = m.header.signatures;
    &&& interface(m.header)
    &&& m.code.len() == ctx.code.len()
    &&& forall |i: int| 0 <= i < m.code.len() ==>
        (#[trigger] m.code[i]).operand.check(ctx.code[i].frame()) is Some
    &&& forall |j: Job, h: Heap, id: nat, live: Store| extends(ctx.store, live)
        && j.valid(ctx.at(live)) && valid_heap(h, live) ==>
        links(#[trigger] target_effect(m, j, h, id, live), ctx.at(live), m.header.regions)
}

pub proof fn typed_lowering(p: Source)
    requires typed(p)
    ensures well_formed(lower(p))
{
    let m = lower(p);
    let ctx = m.header.signatures;
    assert forall |i: int| 0 <= i < m.code.len() implies
        (#[trigger] m.code[i]).operand.check(ctx.code[i].frame()) is Some by {
        assert(typed_block(p, i));
        crate::structure::check_specialization(p.code[i].operand, ctx.code[i].frame());
    }
    assert forall |j: Job, h: Heap, id: nat, live: Store| extends(ctx.store, live)
        && j.valid(ctx.at(live)) && valid_heap(h, live) implies
        links(#[trigger] target_effect(m, j, h, id, live), ctx.at(live), m.header.regions) by {
        block_lowering(p, j, h, id, live);
    }
}

}
