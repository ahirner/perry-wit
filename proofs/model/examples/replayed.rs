use super::*;
use crate::intent::{self, Schema, Site, Token};
use crate::numbers::{Boundary, Float, Format, Numeric};

verus! {

spec fn observed(p: Source, xs: History, e: Event) -> bool {
    replay(p.header, compiled(lower(p), layout(p)), xs) matches Some((result, s))
        && e == result && status(s) == Status::Idle
}

proof fn answer(p: Source, xs: History, e: Event)
    requires typed(p), replay(p.header, guest(p), xs) matches Some((result, s))
        && result == e && status(s) == Status::Idle
    ensures observed(p, xs, e)
{
    module(p);
    assert(agrees(p, layout(p), xs));
}

proof fn run(p: Source, xs: History)
    requires replay(p.header, guest(p), xs) matches Some((_, s)) && s.ready.len() > 0
    ensures ({
        let r = guest(p);
        let s = replay(p.header, r, xs).unwrap().1;
        replay(p.header, r, xs.push(Input::Run)) == r(s, Input::Run)
    })
{
    last_step(p.header, guest(p), xs, Input::Run, replay(p.header, guest(p), xs).unwrap());
}

spec fn parse(alias: bool, id: Option<int>) -> Source {
    let destination = if alias { intent::Context::Open } else { intent::Context::Declared(Schema::IdU64) };
    let site = Site { direct: None, destination };
    let token = literal(Atom::Token(Token::IdRecord(id)));
    script(seq![
        block(token, Action::Decode(site, Dest::Local(if alias { 1 } else { 3 }), Some(at(4)))),
        block(get(0), Action::Store(0, Dest::Local(2))),
        block(get(1), Action::Transfer(Dest::Local(3))),
        block(if id is None { literal(big(7)) } else { get(0) }, Action::Return),
        block(get(0), Action::Return),
    ], Seq::empty())
}

proof fn parse_typed(alias: bool, id: Option<int>)
    ensures typed(parse(alias, id))
{
    let p = parse(alias, id);
    let ctx = p.header.signatures;
    entry(p);
    names_become_slots(p.header.initial, Heap::empty());
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) implies
            links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
                ctx.at(live), 1, objects) by {
            names_become_slots(j, h);
        }
    }
}

spec fn parsed(alias: bool, id: Option<int>) -> Atom {
    match id {
        None => Atom::IdRecord(None),
        Some(i) => Atom::IdRecord(Some(if alias {
            Numeric::Number(Float::from_integer(i))
        } else { Numeric::Big(i) })),
    }
}

spec fn twice() -> History { seq![Input::Run, Input::Run] }

spec fn four() -> History { twice().push(Input::Run).push(Input::Run) }

proof fn decode_timing(alias: bool, id: Option<int>)
    requires id == None || id == Some(9007199254740993int)
    ensures ({
        let p = parse(alias, id);
        let result = if id is None { if alias { big(7) } else { Atom::TypeError } }
            else { parsed(alias, id) };
        observed(p, if alias { four() } else { twice() }, Event::Return(atom(result)))
    })
{
    parse_typed(alias, id);
    let p = parse(alias, id);
    let h = p.header;
    let r = guest(p);
    let x = Input::Run;
    let pre = Seq::empty();
    initialized(h, r);
    assert(initial(h).ready[0] == h.initial);
    run(p, pre);
    let a = r(initial(h), x).unwrap().1;
    let failed = id is None && !alias;
    let arg = atom(if failed { Atom::TypeError } else { parsed(alias, id) });
    assert(a.ready[0] == at(if failed { 4 } else if alias { 1 } else { 3 }).bind(arg));
    names_become_slots(a.ready[0], a.heap);
    run(p, pre.push(x));
    assert(pre.push(x).push(x) =~= twice());
    if !alias {
        answer(p, twice(), Event::Return(arg));
    } else {
        let b = r(a, x).unwrap().1;
        assert(b.ready[0] == at(2).bind(arg));
        assert(b.heap[cell()] == parsed(alias, id));
        names_become_slots(b.ready[0], b.heap);
        run(p, twice());
        let c = r(b, x).unwrap().1;
        assert(c.ready[0] == at(3).bind(arg));
        names_become_slots(c.ready[0], c.heap);
        run(p, twice().push(x));
        answer(p, four(), Event::Return(if id is None { atom(big(7)) } else { arg }));
    }
}

spec fn aliases() -> Source {
    let write = Term::Field(0, Box::new(literal(Atom::Alias(cell()))), Box::new(get(0)));
    script(seq![
        block(literal(Atom::Null), Action::Return),
        block(write, Action::ThroughAlias(Dest::Local(0))),
        block(get(1), Action::Throw(Some(at(3)))),
        block(get(0), Action::Return),
    ], seq![at(1), at(2)])
}

proof fn aliases_typed()
    ensures typed(aliases())
{
    let p = aliases();
    let ctx = p.header.signatures;
    entry(p);
    assert(ctx.store[0] == shared());
    names_become_slots(p.header.initial, Heap::empty());
    reveal_with_fuel(Term::<_>::typed, 3);
    reveal_with_fuel(Term::<_>::output, 3);
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2 || k == 3);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live)) && valid_heap(h, live) implies
            links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
                ctx.at(live), 1, objects) by {
            names_become_slots(j, h);
            assert(live[0] == shared());
            if k == 1 {
                reveal_with_fuel(Term::<_>::eval, 2);
                assert(b.operand.eval(j.frame(h)) == Data::Field(0, Box::new(atom(Atom::Alias(cell()))), Box::new(j.arg)));
            } else if k == 2 {
                assert(at(3).accepts(ctx.at(live), Shape::Atom));
                assert(b.operand.eval(j.frame(h)) is Atom);
            }
        }
    }
}

spec fn minus_zero() -> Numeric { Numeric::Number(Float::Finite(true, 0)) }

spec fn write_then_read() -> History {
    let x = Input::Run;
    Seq::empty().push(x).push(Input::Call(0, atom(Atom::Num(minus_zero())))).push(x).push(x)
        .push(Input::Call(1, atom(Atom::Null))).push(x).push(x)
}

spec fn exported(p: Source, xs: History, boundary: Boundary) -> Option<Numeric> {
    match replay(p.header, compiled(lower(p), layout(p)), xs) {
        Some((Event::Return(Data::Atom(Atom::Num(x) | Atom::IdRecord(Some(x)))), _)) => boundary.export(x),
        _ => None,
    }
}

proof fn catch_read(s: State)
    requires s.ready.len() == 1, s.ready[0].call == at(2)
    ensures ({
        let caught = source(aliases(), s, Input::Run);
        &&& caught.0 == Event::Silent
        &&& caught.1.ready == seq![at(3).bind(atom(cell().read(s.heap)))]
    })
{
    names_become_slots(s.ready[0], s.heap);
    let caught = source(aliases(), s, Input::Run);
    assert(caught.0 == Event::Silent);
    assert(caught.1.ready =~= seq![at(3).bind(atom(cell().read(s.heap)))]);
}

proof fn persistent_zero()
    ensures
        observed(aliases(), write_then_read(), Event::Return(atom(Atom::Num(minus_zero())))),
        exported(aliases(), write_then_read(), Boundary::Float(Format::Binary64)) == Some(minus_zero()),
        exists |i: int| #[trigger] crate::effects::wrote(aliases(), write_then_read(), cell(), i)
{
    aliases_typed();
    let p = aliases();
    let h = p.header;
    let r = guest(p);
    let x = Input::Run;
    let value = atom(Atom::Num(minus_zero()));
    let write = Input::Call(0, value);
    let read = Input::Call(1, atom(Atom::Null));
    let init = Seq::empty().push(x);
    initialized(h, r);
    run(p, Seq::empty());
    assert(initial(h).ready[0] == h.initial);
    assert(h.exports[0] == at(1));
    assert(h.exports[1] == at(2));
    last_step(h, r, init, write, r(initial(h), x).unwrap());
    let a = replay(h, r, init.push(write)).unwrap().1;
    assert(a.ready[0] == at(1).bind(value));
    reveal_with_fuel(Term::<_>::eval, 3);
    run(p, init.push(write));
    let b = r(a, x).unwrap().1;
    assert(b.ready[0] == at(0).bind(value));
    assert(b.heap.contains_key(cell()) && b.heap[cell()] == Atom::Num(minus_zero()));
    run(p, init.push(write).push(x));
    let done = init.push(write).push(x).push(x);
    last_step(h, r, done, read, r(b, x).unwrap());
    let c = replay(h, r, done.push(read)).unwrap().1;
    assert(c.ready[0] == at(2).bind(atom(Atom::Null)));
    catch_read(c);
    run(p, done.push(read));
    let d = r(c, x).unwrap().1;
    assert(d.ready[0] == at(3).bind(value));
    run(p, done.push(read).push(x));
    answer(p, write_then_read(), Event::Return(value));
    crate::effects::origin(p, write_then_read(), cell(), r(d, x).unwrap());
}

proof fn record_boundary()
    ensures ({
        let id = Some(9007199254740993int);
        let u64_field = Boundary::Integer(Integer { width: Width::W64, signed: false });
        &&& exported(parse(false, id), twice(), u64_field) == Some(Numeric::Big(9007199254740993))
        &&& exported(parse(true, id), four(), u64_field) == None
        &&& exported(parse(true, id), four(), Boundary::Float(Format::Binary64)) ==
            Some(Numeric::Number(Float::Finite(false, 9007199254740992 * crate::numbers::unit())))
    })
{
    intent::two_destinations();
    decode_timing(false, Some(9007199254740993int));
    decode_timing(true, Some(9007199254740993int));
}

enum Use { Call, Copy, Distinct }

spec fn projection() -> Projection { Projection { pc: 2, slots: seq![0nat] } }

spec fn consume(mode: Use) -> Term<Atom> {
    let first = Term::Get(0, Box::new(get(0)));
    let second = match mode {
        Use::Call => literal(big(8)),
        Use::Copy => first,
        Use::Distinct => Term::Get(1, Box::new(get(0))),
    };
    Term::Field(0, Box::new(first), Box::new(second))
}

spec fn functions(mode: Use) -> Source {
    let views = seq![projection(), projection()];
    let p = script(seq![
        block(literal(Atom::Null), Action::Create(views, Dest::Local(1))),
        block(consume(mode), if mode is Call { Action::Invoke } else { Action::Same }),
        block(get(0), Action::Return),
    ], Seq::empty());
    let ctx = p.header.signatures;
    let refs = Signature { arg: fields(2, 0), captures: seq![shared()] };
    let signatures = Context { code: ctx.code.update(1, refs), ..ctx };
    Program { header: Header { signatures, ..p.header }, ..p }
}

proof fn pair_shape(mode: Use)
    ensures ({
        let frame = Shape::Field(0, Box::new(fields(2, 0)), Box::new(fields(1, 1)));
        &&& consume(mode).typed(frame)
        &&& consume(mode).output(frame) == Shape::Field(0, Box::new(Shape::Atom), Box::new(Shape::Atom))
    })
{
    reveal_with_fuel(Term::<_>::typed, 4);
    reveal_with_fuel(Term::<_>::output, 4);
    reveal_with_fuel(fields, 3);
    reveal_with_fuel(Shape::member, 2);
}

proof fn functions_typed(mode: Use)
    ensures typed(functions(mode))
{
    let p = functions(mode);
    let ctx = p.header.signatures;
    assert(completion(p.header, true, Atom::Null));
    names_become_slots(p.header.initial, Heap::empty());
    pair_shape(mode);
    assert(ctx.store[0] == shared());
    assert(projection().slots[0] == 0);
    assert(projection().checked(ctx, seq![shared()]));
    assert forall |k: int| 0 <= k < p.code.len() implies #[trigger] typed_block(p, k) by {
        let b = p.code[k];
        assert(k == 0 || k == 1 || k == 2);
        assert(b.operand.typed(ctx.code[k].frame()));
        assert(b.action.checked(ctx, ctx.code[k].captures, b.operand.output(ctx.code[k].frame())));
        assert forall |j: Job, h: Heap, id: nat, live: Store, objects: Functions|
            j.call.pc == k && extends(ctx.store, live) && j.valid(ctx.at(live))
                && valid_heap(h, live) && callable_objects(objects, ctx.at(live)) implies
            links(#[trigger] b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects),
                ctx.at(live), 1, objects) by {
            if k == 0 {
                tuple_shape(crate::functions::references(objects.len(), 2), 0);
                assert(projection().close(j.call.env).env =~= j.call.env);
                let e = b.action.effect(j.call.env, h, b.operand.eval(j.frame(h)), id, live, objects);
                assert(e.created[0] == projection().close(j.call.env));
                assert(e.created[1] == e.created[0]);
                assert(e.created[0].accepts(ctx.at(live), Shape::Atom));
                assert(e.now().unwrap().valid(ctx.at(live)));
            } else if k == 1 && mode is Call {
                reveal_with_fuel(Term::<_>::eval, 2);
                assert(b.operand.eval(j.frame(h)) == Data::Field(0, Box::new(get(0).eval(j.frame(h)).lookup(0)), Box::new(atom(big(8)))));
                if let Data::Atom(Atom::Function(f)) = get(0).eval(j.frame(h)).lookup(0) {
                    if f.live(objects) { assert(objects[f.index as int].accepts(ctx.at(live), Shape::Atom)); }
                }
            }
        }
    }
}

proof fn guest_functions(mode: Use)
    ensures if mode is Call {
        observed(functions(mode), twice().push(Input::Run), Event::Return(atom(big(8))))
    } else {
        observed(functions(mode), twice(), Event::Return(atom(Atom::Bool(mode is Copy))))
    }
{
    functions_typed(mode);
    let p = functions(mode);
    let h = p.header;
    let r = guest(p);
    let start = initial(h);
    let x = Input::Run;
    initialized(h, r);
    run(p, Seq::empty());
    assert(start.ready[0] == h.initial);
    let views = seq![projection(), projection()];
    assert(views[0] == projection() && views[1] == projection());
    crate::functions::creation(start, h.initial.call.env, views, Dest::Local(1), atom(Atom::Null));
    let a = r(start, x).unwrap().1;
    let j = a.ready[0];
    assert(j.call == at(1));
    let ids = crate::functions::references(0, 2);
    assert(j.arg == crate::schemes::tuple(ids, 0));
    crate::schemes::position(ids, 0, 0);
    crate::schemes::position(ids, 0, 1);
    assert(j.arg.lookup(0) == atom(Atom::Function(FunctionId { index: 0 })));
    assert(j.arg.lookup(1) == atom(Atom::Function(FunctionId { index: 1 })));
    names_become_slots(j, a.heap);
    let first = j.arg.lookup(0);
    let next = match mode { Use::Call => atom(big(8)), Use::Copy => first, Use::Distinct => j.arg.lookup(1) };
    assert(consume(mode).eval(j.frame(a.heap)) == Data::Field(0, Box::new(first), Box::new(next))) by {
        reveal_with_fuel(Term::<_>::eval, 2);
    }
    assert(a.functions.len() == 2);
    assert(p.code[1].operand == consume(mode));
    run(p, Seq::empty().push(x));
    assert(Seq::empty().push(x).push(x) =~= twice());
    if mode is Call {
        let b = r(a, x).unwrap().1;
        assert(projection().close(h.initial.call.env).env =~= at(2).env);
        assert(a.functions[0] == at(2));
        assert(b.ready[0] == at(2).bind(atom(big(8))));
        names_become_slots(b.ready[0], b.heap);
        run(p, twice());
        answer(p, twice().push(x), Event::Return(atom(big(8))));
    } else {
        assert(r(a, x).unwrap().0 == Event::Return(atom(Atom::Bool(mode is Copy))));
        answer(p, twice(), Event::Return(atom(Atom::Bool(mode is Copy))));
    }
}

pub(super) proof fn acceptance() {
    guest_functions(Use::Call);
    guest_functions(Use::Copy);
    guest_functions(Use::Distinct);
    decode_timing(false, None);
    decode_timing(true, None);
    record_boundary();
    persistent_zero();
}

}
