use crate::intent::{Site, Token, decode};
use crate::structure::{Shape, Term, Tree, Value};
use crate::numbers::{Float, Integer, Numeric, Width, magnitude, unit};
use crate::logical::{Logical, atoms};
use crate::schemes::tuple;
pub use crate::functions::{Functions, FunctionId, callable_objects};
use vstd::prelude::*;

verus! {

pub struct Cell { pub identity: nat }
pub struct Binding { pub region: nat, pub domain: Logical<Atom> }
pub type Store = Seq<Binding>;

pub open spec fn extends<A>(base: Seq<A>, live: Seq<A>) -> bool {
    &&& base.len() <= live.len()
    &&& forall |i: int| 0 <= i < base.len() ==> #[trigger] live[i] == base[i]
}

pub type Env = Seq<Cell>;
pub struct Closure { pub pc: nat, pub env: Env }
pub struct Projection { pub pc: nat, pub slots: Seq<nat> }

impl Projection {
    pub open spec fn scoped(self, width: nat) -> bool {
        forall |i: int| 0 <= i < self.slots.len() ==> #[trigger] self.slots[i] < width
    }

    pub open spec fn checked(self, ctx: Context, captures: Store) -> bool {
        let target = ctx.code[self.pc as int];
        &&& self.pc < ctx.code.len()
        &&& target.arg == Shape::Atom
        &&& self.scoped(captures.len())
        &&& target.captures.len() == self.slots.len()
        &&& forall |i: int| 0 <= i < self.slots.len() ==>
            target.captures[i] == captures[#[trigger] self.slots[i] as int]
    }

    pub open spec fn close(self, env: Env) -> Closure {
        Closure { pc: self.pc, env: Seq::new(self.slots.len(), |i: int| env[self.slots[i] as int]) }
    }
}

pub enum Atom {
    Undefined,
    Null,
    Bool(bool),
    Text(Seq<u16>),
    Num(Numeric),
    Function(FunctionId),
    Alias(Cell),
    Token(Token),
    IdRecord(Option<Numeric>),
    TypeError,
    RangeError,
}

pub type Data = Value<Atom>;
pub type Heap = IMap<Cell, Atom>;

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
pub struct Signature { pub captures: Store, pub arg: Shape }
pub struct Context { pub code: Seq<Signature>, pub store: Store }

impl Context {
    pub open spec fn at(self, store: Store) -> Self { Self { store, ..self } }
}

impl Closure {
    pub open spec fn accepts(self, ctx: Context, arg: Shape) -> bool {
        let sig = ctx.code[self.pc as int];
        &&& self.pc < ctx.code.len()
        &&& sig.arg == arg
        &&& self.env.len() == sig.captures.len()
        &&& forall |i: int| 0 <= i < self.env.len() ==> {
            let c = #[trigger] self.env[i];
            c.live(ctx.store) && c.binding(ctx.store) == sig.captures[i]
        }
    }

    pub open spec fn bind(self, arg: Data) -> Job { Job { call: self, arg } }
}

impl Job {
    pub open spec fn valid(self, ctx: Context) -> bool {
        self.call.accepts(ctx, self.arg.shape())
    }

    pub open spec fn captures(self, heap: Heap) -> Seq<Data> {
        Seq::new(self.call.env.len(), |i: int| Data::Atom(self.call.env[i].read(heap)))
    }

    pub open spec fn frame(self, heap: Heap) -> Data {
        Data::Field(0, Box::new(self.arg), Box::new(tuple(self.captures(heap), 1)))
    }
}

pub open spec fn fields(n: nat, first: nat) -> Shape
    decreases n
{
    if n == 0 { Shape::End }
    else { Shape::Field(first, Box::new(Shape::Atom), Box::new(fields((n - 1) as nat, first + 1))) }
}

pub proof fn tuple_shape(xs: Seq<Data>, first: nat)
    requires forall |i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Atom
    ensures tuple(xs, first).shape() == fields(xs.len(), first)
    decreases xs.len()
{
    reveal_with_fuel(Value::<_>::shape, 2);
    if xs.len() > 0 {
        assert(xs[0] is Atom);
        assert forall |i: int| 0 <= i < xs.skip(1).len() implies #[trigger] xs.skip(1)[i] is Atom by {
            assert(xs.skip(1)[i] == xs[i + 1]);
        }
        tuple_shape(xs.skip(1), first + 1);
    }
}

impl Signature {
    pub open spec fn frame(self) -> Shape {
        Shape::Field(0, Box::new(self.arg), Box::new(fields(self.captures.len(), 1)))
    }
}

pub enum Dest { Local(nat), Closed(Closure) }

impl Dest {
    pub open spec fn accepts(self, ctx: Context, captures: Store, arg: Shape) -> bool {
        match self {
            Self::Local(pc) => pc < ctx.code.len() && ctx.code[pc as int] == Signature { captures, arg },
            Self::Closed(f) => f.accepts(ctx, arg),
        }
    }

    pub open spec fn close(self, env: Env) -> Closure {
        match self { Self::Local(pc) => Closure { pc, env }, Self::Closed(f) => f }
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
    Publish(Seq<FunctionId>),
    Throw(Data),
    Request(nat, Data),
}

pub enum Continuation { Pass(Job), Written(Closure, Cell) }

pub struct Effect {
    pub event: Event,
    pub next: Option<Continuation>,
    pub later: Option<Job>,
    pub request: Option<Wait>,
    pub created: Functions,
    pub bindings: Store,
    pub writes: Heap,
}

impl Effect {
    pub open spec fn now(self) -> Option<Job> {
        match self.next {
            None => None,
            Some(Continuation::Pass(j)) => Some(j),
            Some(Continuation::Written(f, c)) => Some(f.bind(Data::Atom(self.writes[c]))),
        }
    }

    pub open spec fn after(self, store: Store) -> Store {
        if self.bindings.len() == 0 { store } else { store + self.bindings }
    }
}

pub open spec fn idle() -> Effect {
    Effect { event: Event::Silent, next: None, later: None, request: None,
        created: Seq::empty(), bindings: Seq::empty(), writes: Heap::empty() }
}

pub open spec fn jump(c: Closure, arg: Data) -> Effect {
    Effect { next: Some(Continuation::Pass(c.bind(arg))), ..idle() }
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
    Enter(Store, nat),
    Create(Seq<Projection>, Dest),
    Publish(Seq<nat>),
    Same,
    Store(nat, Dest),
    ThroughAlias(Dest),
    Compute(nat, Arithmetic, Dest, Option<Closure>),
    Update(nat, Arithmetic, Dest, Option<Closure>),
    Queue(Dest, Dest),
    Await(Dest),
    Request(Wait, Option<Dest>),
}

pub open spec fn store(c: Cell, v: Atom, next: Closure) -> Effect {
    Effect { writes: Heap::empty().insert(c, v), next: Some(Continuation::Written(next, c)), ..idle() }
}

impl Action {
    pub open spec fn checked(self, ctx: Context, captures: Store, operand: Shape) -> bool {
        let pair = operand matches Shape::Field(_, a, b) && *a == Shape::Atom && *b == Shape::Atom;
        match self {
            Self::Return => true,
            Self::Transfer(d) | Self::Await(d) => d.accepts(ctx, captures, operand),
            Self::Queue(job, d) => job.accepts(ctx, captures, operand) && d.accepts(ctx, captures, operand),
            Self::Request(w, next) => prepared(w, ctx)
                && (next matches Some(d) ==> d.accepts(ctx, captures, operand)),
            Self::Throw(h) => h matches Some(f) ==> f.accepts(ctx, operand),
            Self::Invoke | Self::Same => pair,
            Self::Enter(bs, pc) => {
                &&& Dest::Local(pc).accepts(ctx, bs + captures, operand)
                &&& forall |i: nat| i < bs.len() ==> #[trigger] operand.member(i) == Some(Shape::Atom)
            },
            Self::Create(views, d) => d.accepts(ctx, captures, fields(views.len(), 0))
                && forall |i: int| 0 <= i < views.len() ==> #[trigger] views[i].checked(ctx, captures),
            Self::Publish(slots) => forall |i: int| 0 <= i < slots.len() ==>
                operand.member(#[trigger] slots[i]) == Some(Shape::Atom),
            Self::Store(i, d) => i < captures.len() && operand == Shape::Atom && d.accepts(ctx, captures, operand),
            Self::ThroughAlias(d) => pair && d.accepts(ctx, captures, Shape::Atom),
            Self::Decode(_, d, h) | Self::Compute(_, _, d, h) | Self::Update(_, _, d, h) => {
                &&& match self {
                    Self::Compute(i, ..) | Self::Update(i, ..) => i < captures.len(),
                    _ => true,
                }
                &&& operand == Shape::Atom
                &&& d.accepts(ctx, captures, Shape::Atom)
                &&& h matches Some(f) ==> f.accepts(ctx, Shape::Atom)
            },
        }
    }

    pub open spec fn resolve(self) -> Self {
        match self {
            Self::Decode(site, d, h) => Self::Decode(Site::explicit(site.resolve()), d, h),
            _ => self,
        }
    }

    pub proof fn resolution(self, env: Env, h: Heap, v: Data, id: nat, live: Store, objects: Functions)
        ensures self.resolve().effect(env, h, v, id, live, objects) == self.effect(env, h, v, id, live, objects)
    {}

    pub open spec fn effect(self, env: Env, heap: Heap, v: Data, id: nat, live: Store, objects: Functions) -> Effect {
        let error = raise(Data::Atom(Atom::TypeError), None);
        match self {
            Self::Return => Effect { event: Event::Return(v), ..idle() },
            Self::Decode(site, d, h) => match v {
                Data::Atom(Atom::Token(raw)) => match decode(site.resolve(), raw) {
                    Some(x) => jump(d.close(env), Data::Atom(x)),
                    None => raise(Data::Atom(Atom::TypeError), h),
                },
                _ => raise(Data::Atom(Atom::TypeError), h),
            },
            Self::Throw(handler) => raise(v, handler),
            Self::Transfer(d) => jump(d.close(env), v),
            Self::Invoke => match v {
                Data::Field(_, f, arg) => match *f {
                    Data::Atom(Atom::Function(k)) if k.live(objects) => jump(k.entry(objects), *arg),
                    _ => error,
                },
                _ => error,
            },
            Self::Enter(bindings, pc) => crate::allocation::enter(live, bindings, env, v, pc),
            Self::Create(views, d) => crate::functions::create(objects, env, views, d),
            Self::Publish(slots) => crate::functions::publish(objects, v, slots),
            Self::Same => match v {
                Data::Field(_, a, b) => match (*a, *b) {
                    (Data::Atom(Atom::Function(x)), Data::Atom(Atom::Function(y)))
                        if x.live(objects) && y.live(objects) => Effect { event: x.same(y), ..idle() },
                    _ => error,
                },
                _ => error,
            },
            Self::Store(i, d) => match v {
                Data::Atom(x) => store(env[i as int], x, d.close(env)),
                _ => error,
            },
            Self::ThroughAlias(d) => match v {
                Data::Field(_, place, value) => match (*place, *value) {
                    (Data::Atom(Atom::Alias(a)), Data::Atom(x)) => store(a, x, d.close(env)),
                    _ => error,
                },
                _ => error,
            },
            Self::Compute(i, op, d, h) | Self::Update(i, op, d, h) => match v {
                Data::Atom(y) => match op.apply(env[i as int].read(heap), y) {
                    Ok(x) => if self is Update { store(env[i as int], x, d.close(env)) }
                        else { jump(d.close(env), Data::Atom(x)) },
                    Err(e) => raise(Data::Atom(e), h),
                },
                _ => error,
            },
            Self::Queue(job, d) => Effect {
                later: Some(job.close(env).bind(v)), ..jump(d.close(env), v)
            },
            Self::Await(k) => Effect { later: Some(k.close(env).bind(v)), ..idle() },
            Self::Request(w, d) => Effect {
                event: Event::Request(id, v), request: Some(w),
                next: match d { Some(k) => Some(Continuation::Pass(k.close(env).bind(v))), None => None },
                ..idle()
            },
        }
    }
}

// Pointwise typing of a transfer, without reference to a target, a queue or a history.
pub open spec fn links(e: Effect, ctx: Context, regions: nat, objects: Functions) -> bool {
    let next = ctx.at(e.after(ctx.store));
    &&& e.next matches Some(Continuation::Written(_, c)) ==> e.writes.contains_key(c)
    &&& e.now() matches Some(j) ==> j.valid(next)
    &&& e.later matches Some(j) ==> j.valid(next)
    &&& e.request matches Some(w) ==> prepared(w, next)
    &&& callable_objects(e.created, next)
    &&& e.event matches Event::Publish(fs) ==> forall |i: int| 0 <= i < fs.len() ==>
        #[trigger] fs[i].live(objects)
    &&& forall |c: Cell| #[trigger] e.writes.contains_key(c) ==>
        c.admits(next.store, e.writes[c]) && c.binding(next.store).region < regions
    &&& forall |c: Cell| ctx.store.len() <= c.identity < next.store.len() ==>
        #[trigger] e.writes.contains_key(c)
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
            Data::Named(_, x) | Data::Variant(_, x, _) => self.allowed(store, *x),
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
    &&& b.action.checked(ctx, ctx.code[i].captures, b.operand.output(ctx.code[i].frame()))
    &&& b.operand.typed(ctx.code[i].frame())
    &&& forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
        j.call.pc == i && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live)
        && callable_objects(objects, ctx.at(live)) ==>
        links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
            ctx.at(live), p.header.regions, objects)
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

pub open spec fn source_effect(p: Source, j: Job, heap: Heap, id: nat, live: Store, objects: Functions) -> Effect {
    let b = p.code[j.call.pc as int];
    b.action.effect(j.call.env, heap, b.operand.eval(j.frame(heap)), id, live, objects)
}

pub open spec fn target_effect(m: Mir, j: Job, heap: Heap, id: nat, live: Store, objects: Functions) -> Effect {
    let b = m.code[j.call.pc as int];
    b.action.effect(j.call.env, heap, b.operand.run(j.frame(heap)), id, live, objects)
}

pub proof fn block_lowering(p: Source, j: Job, h: Heap, id: nat, live: Store, objects: Functions)
    requires typed(p), extends(p.header.signatures.store, live),
        j.valid(p.header.signatures.at(live)), valid_heap(h, live),
        callable_objects(objects, p.header.signatures.at(live))
    ensures
        j.call.pc < lower(p).code.len(),
        source_effect(p, j, h, id, live, objects) == target_effect(lower(p), j, h, id, live, objects),
        links(source_effect(p, j, h, id, live, objects), p.header.signatures.at(live), p.header.regions, objects)
{
    let i = j.call.pc as int;
    assert(typed_block(p, i));
    tuple_shape(j.captures(h), 1);
    assert(j.frame(h).shape() == p.header.signatures.code[i].frame());
    crate::structure::specialize(p.code[i].operand, j.frame(h));
    p.code[i].action.resolution(j.call.env, h, p.code[i].operand.eval(j.frame(h)), id, live, objects);
}

pub open spec fn well_formed(m: Mir) -> bool {
    let ctx = m.header.signatures;
    &&& interface(m.header)
    &&& m.code.len() == ctx.code.len()
    &&& forall |i: int| 0 <= i < m.code.len() ==>
        (#[trigger] m.code[i]).operand.check(ctx.code[i].frame()) is Some
            && m.code[i].action.checked(ctx, ctx.code[i].captures,
                m.code[i].operand.check(ctx.code[i].frame()).unwrap())
    &&& forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions| extends(ctx.store, live)
        && j.valid(ctx.at(live)) && valid_heap(h, live)
        && callable_objects(objects, ctx.at(live)) ==>
        links(#[trigger] target_effect(m, j, h, id, live, objects), ctx.at(live), m.header.regions, objects)
}

pub proof fn typed_lowering(p: Source)
    requires typed(p)
    ensures well_formed(lower(p))
{
    let m = lower(p);
    let ctx = m.header.signatures;
    assert forall |i: int| 0 <= i < m.code.len() implies
        (#[trigger] m.code[i]).operand.check(ctx.code[i].frame()) is Some
            && m.code[i].action.checked(ctx, ctx.code[i].captures,
                m.code[i].operand.check(ctx.code[i].frame()).unwrap()) by {
        assert(typed_block(p, i));
        crate::structure::check_specialization(p.code[i].operand, ctx.code[i].frame());
    }
    assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions| extends(ctx.store, live)
        && j.valid(ctx.at(live)) && valid_heap(h, live)
        && callable_objects(objects, ctx.at(live)) implies
        links(#[trigger] target_effect(m, j, h, id, live, objects), ctx.at(live), m.header.regions, objects) by {
        block_lowering(p, j, h, id, live, objects);
    }
}

}
