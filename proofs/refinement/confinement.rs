//! One local allocation can use its SSA name as a mutable slot in this activation.
//! Check the entire use chain before letting any operation observe a shorter history.
use crate::data::{Mir, MirOp, Operator, Slot, TargetModule, VALUE};
use crate::semantics::World;
use crate::target::{At, Machine, run};
use vstd::prelude::*;

verus! {

spec fn in_row(slots: Seq<Slot>, id: usize) -> bool {
    exists|k: int| 0 <= k < slots.len() && (#[trigger] slots[k]).value == id
}

fn contains(slots: &Vec<Slot>, id: usize) -> (yes: bool)
    ensures yes == in_row(slots@, id)
{
    for i in 0..slots.len()
        invariant forall|k: int| 0 <= k < i ==> (#[trigger] slots[k]).value != id
    {
        if slots[i].value == id {
            assert(slots[i as int].value == id);
            return true;
        }
    }
    false
}

spec fn reads(op: MirOp, id: usize) -> bool {
    match op {
        MirOp::Atom(..) | MirOp::Function(..) | MirOp::Block(..) => false,
        MirOp::Copy(_, x) | MirOp::Environment(_, x) | MirOp::Project(_, x, _)
        | MirOp::Operate(_, _, x, _) | MirOp::Throw(x) | MirOp::Return(x) => x == id,
        MirOp::Row(_, slots) => in_row(slots@, id),
        MirOp::CondBr(test, yes, no) => test == id || yes.args@.contains(id) || no.args@.contains(id),
        MirOp::Br(edge) => edge.args@.contains(id),
        MirOp::Unsupported => true,
    }
}

fn uses(op: &MirOp, id: usize) -> (yes: bool)
    ensures yes == reads(*op, id)
{
    match op {
        MirOp::Atom(..) | MirOp::Function(..) | MirOp::Block(..) => false,
        MirOp::Copy(_, x) | MirOp::Environment(_, x) | MirOp::Project(_, x, _)
        | MirOp::Operate(_, _, x, _) | MirOp::Throw(x) | MirOp::Return(x) => *x == id,
        MirOp::Row(_, slots) => contains(slots, id),
        MirOp::CondBr(test, yes, no) => *test == id || yes.args.contains(&id) || no.args.contains(&id),
        MirOp::Br(edge) => edge.args.contains(&id),
        MirOp::Unsupported => true,
    }
}

spec fn exclusive(body: Seq<MirOp>, id: usize, user: int) -> bool {
    forall|i: int| 0 <= i < body.len() && i != user ==> !reads(#[trigger] body[i], id)
}

fn only(body: &Vec<MirOp>, id: usize, user: usize) -> (ok: bool)
    ensures ok ==> exclusive(body@, id, user as int)
{
    for i in 0..body.len()
        invariant forall|k: int| 0 <= k < i && k != user ==> !reads(#[trigger] body[k], id)
    {
        if i != user && uses(&body[i], id) { return false; }
    }
    true
}

// A row containing the location is consumed exactly once, by the next instruction.
// A closure may retain it only when even the closure's environment is never projected.
spec fn permitted(body: Seq<MirOp>, i: int, cell: usize) -> bool {
    !reads(body[i], cell) || (i + 1 < body.len() && match (body[i], body[i + 1]) {
        (MirOp::Row(r, slots), MirOp::Operate(out, op, arg, None)) =>
            r == arg && exclusive(body, r, i + 1) && match op {
                Operator::Get(k) => k == VALUE && slots.len() == 1 && slots[0].name == 0 && slots[0].value == cell,
                Operator::Set(k) => k == VALUE && slots.len() == 2 && slots[0].name == 0 && slots[0].value == cell
                    && slots[1].name == 1 && slots[1].value != cell && exclusive(body, out, body.len() as int),
                Operator::Closure(_) => exclusive(body, out, body.len() as int),
                _ => false,
            },
        _ => false,
    })
}

spec fn captured(body: Seq<MirOp>, i: int, cell: usize) -> bool {
    0 <= i && i + 1 < body.len() && reads(body[i], cell)
        && (body[i + 1] matches MirOp::Operate(_, Operator::Closure(_), _, _))
}

spec fn private(body: Seq<MirOp>, cell: usize) -> bool {
    &&& exists|i: int| #[trigger] captured(body, i, cell)
    &&& forall|i: int| 0 <= i < body.len() ==> #[trigger] permitted(body, i, cell)
}

fn confined(body: &Vec<MirOp>, cell: usize) -> (ok: bool)
    ensures ok ==> private(body@, cell)
{
    let mut held = false;
    for i in 0..body.len()
        invariant
            held ==> exists|j: int| #[trigger] captured(body@, j, cell),
            forall|k: int| 0 <= k < i ==> #[trigger] permitted(body@, k, cell)
    {
        if !uses(&body[i], cell) { continue; }
        if i + 1 == body.len() { return false; }
        let MirOp::Row(row, slots) = &body[i] else { return false; };
        let MirOp::Operate(out, op, arg, None) = &body[i + 1] else { return false; };
        if row != arg || !only(body, *row, i + 1) { return false; }
        match op {
            Operator::Get(k) => {
                if *k != VALUE || slots.len() != 1 || slots[0].name != 0 || slots[0].value != cell { return false; }
            },
            Operator::Set(k) => {
                if *k != VALUE || slots.len() != 2 || slots[0].name != 0 || slots[0].value != cell
                    || slots[1].name != 1 || slots[1].value == cell || !only(body, *out, body.len()) { return false; }
            },
            Operator::Closure(_) => {
                if !only(body, *out, body.len()) { return false; }
                assert(captured(body@, i as int, cell));
                held = true;
            },
            _ => return false,
        }
        assert(permitted(body@, i as int, cell));
    }
    held
}

spec fn allocation(body: Seq<MirOp>, i: int, cell: usize) -> bool {
    0 < i < body.len() && match (body[i - 1], body[i]) {
        (MirOp::Row(r, slots), MirOp::Operate(out, Operator::Cell, arg, None)) =>
            out == cell && r == arg && slots.len() == 1 && slots[0].name == VALUE && slots[0].value != cell,
        _ => false,
    }
}

// The initial value and each write replace just this slot. A load takes a snapshot.
// The row used for closure creation thus records the current value on either side.
spec fn transfer(body: Seq<MirOp>, i: int, site: int, cell: usize) -> MirOp {
    if i == 0 { body[i] }
    else if let MirOp::Row(_, slots) = body[i - 1] {
        if i == site { MirOp::Copy(cell, slots[0].value) }
        else if in_row(slots@, cell) {
            match body[i] {
                MirOp::Operate(out, Operator::Get(_), _, _) => MirOp::Copy(out, cell),
                MirOp::Operate(_, Operator::Set(_), _, _) => MirOp::Copy(cell, slots[1].value),
                _ => body[i],
            }
        } else { body[i] }
    } else { body[i] }
}

spec fn projected(raw: Seq<MirOp>, public: Seq<MirOp>, site: int, cell: usize) -> bool {
    &&& allocation(raw, site, cell)
    &&& public.len() == raw.len()
    &&& private(raw, cell)
    &&& forall|i: int| 0 <= i < raw.len() ==> (#[trigger] public[i]) == transfer(raw, i, site, cell)
}

// A confined address has one payload in the current activation. Mutating it
// cannot change the SSA values of earlier loads or another cell.
spec fn update(s: Machine, dst: usize, src: usize) -> Machine {
    if s.at is Running {
        if s.values.contains_key(src) {
            Machine { values: s.values.insert(dst, s.values[src]), ..s }
        } else { s.go(At::Stuck) }
    } else { s }
}

// Decode the original receiver and value operands independently of the copies.
spec fn local_step(s: Machine, raw: Seq<MirOp>, i: int, site: int, cell: usize, w: World) -> Machine {
    if i > 0 {
        match (raw[i - 1], raw[i]) {
            (MirOp::Row(r, slots), MirOp::Operate(out, op, arg, None)) if r == arg && slots.len() > 0 => {
                let x = slots[0].value;
                match op {
                    Operator::Cell if i == site => update(s, out, x),
                    Operator::Get(k) if k == VALUE && x == cell => update(s, out, x),
                    Operator::Set(k) if k == VALUE && x == cell => update(s, x, slots[1].value),
                    _ => s.step(raw[i], w),
                }
            },
            _ => s.step(raw[i], w),
        }
    } else { s.step(raw[i], w) }
}

spec fn local_run(raw: Seq<MirOp>, site: int, cell: usize, n: int, start: Machine, w: World) -> Machine
    decreases n
{
    if n <= 0 { start }
    else { local_step(local_run(raw, site, cell, n - 1, start, w), raw, n - 1, site, cell, w) }
}

spec fn simulates(raw: Seq<MirOp>, public: Seq<MirOp>, site: int, cell: usize) -> bool {
    forall|n: int, s: Machine, w: World| 0 <= n <= raw.len() ==>
        #[trigger] run(public.take(n), s, w) == local_run(raw, site, cell, n, s, w)
}

proof fn prefix(raw: Seq<MirOp>, public: Seq<MirOp>, site: int, cell: usize, n: int, start: Machine, w: World)
    requires projected(raw, public, site, cell), 0 <= n <= raw.len()
    ensures run(public.take(n), start, w) == local_run(raw, site, cell, n, start, w)
    decreases n
{
    hide(crate::semantics::perform);
    if n == 0 { return; }
    let i = n - 1;
    prefix(raw, public, site, cell, i, start, w);
    assert(public.take(n).drop_last() =~= public.take(i));
    assert(public.take(n).last() == public[i]);
    if i > 0 {
        assert(permitted(raw, i - 1, cell));
        if let MirOp::Row(_, slots) = raw[i - 1] {
            if slots.len() > 0 && slots[0].value == cell { assert(in_row(slots@, cell)); }
        }
    }
    assert(public[i] == transfer(raw, i, site, cell));
}

proof fn simulate(raw: Seq<MirOp>, public: Seq<MirOp>, site: int, cell: usize)
    requires projected(raw, public, site, cell)
    ensures simulates(raw, public, site, cell)
{
    assert forall|n: int, s: Machine, w: World| 0 <= n <= raw.len() implies
        #[trigger] run(public.take(n), s, w) == local_run(raw, site, cell, n, s, w) by {
        prefix(raw, public, site, cell, n, s, w);
    }
}

pub closed spec fn image(m: Mir, public: Mir) -> bool {
    public == (Mir { body: public.body, ..m }) && (public.body@ == m.body@
        || exists|site: int, cell: usize| #[trigger] projected(m.body@, public.body@, site, cell)
            && simulates(m.body@, public.body@, site, cell))
}

fn project(body: &mut Vec<MirOp>)
    ensures final(body)@ == old(body)@
        || exists|site: int, cell: usize| #[trigger] projected(old(body)@, final(body)@, site, cell)
            && simulates(old(body)@, final(body)@, site, cell)
{
    let count = body.len();
    for site in 1..count
        invariant *body == *old(body), body.len() == count
    {
        let MirOp::Operate(cell, Operator::Cell, arg, None) = body[site] else { continue; };
        let MirOp::Row(row, slots) = &body[site - 1] else { continue; };
        if *row != arg || slots.len() != 1 || slots[0].name != VALUE || slots[0].value == cell { continue; }
        if !confined(body, cell) { continue; }
        let ghost original = body@;
        assert(allocation(original, site as int, cell));
        let mut i = body.len();
        while i > 0
            invariant
                0 < site < original.len(), allocation(original, site as int, cell),
                private(original, cell),
                body.len() == original.len(), i <= body.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] body[k]) == original[k],
                forall|k: int| i <= k < original.len() ==> (#[trigger] body[k]) == transfer(original, k, site as int, cell),
            decreases i
        {
            i -= 1;
            if i == 0 { continue; }
            let MirOp::Row(_, slots) = &body[i - 1] else { continue; };
            let change = if i == site {
                Some(MirOp::Copy(cell, slots[0].value))
            } else if contains(slots, cell) {
                assert(permitted(original, i - 1, cell));
                match body[i] {
                    MirOp::Operate(out, Operator::Get(_), _, _) => Some(MirOp::Copy(out, cell)),
                    MirOp::Operate(_, Operator::Set(_), _, _) => Some(MirOp::Copy(cell, slots[1].value)),
                    _ => None,
                }
            } else { None };
            if let Some(op) = change { body.set(i, op); }
        }
        assert(projected(old(body)@, body@, site as int, cell));
        proof { simulate(old(body)@, body@, site as int, cell); }
        return;
    }
}

pub open spec fn observes(raw: TargetModule, public: TargetModule) -> bool {
    &&& raw.constants == public.constants && raw.unbound_exports == public.unbound_exports
    &&& raw.functions.len() == public.functions.len()
    &&& forall|i: int| 0 <= i < raw.functions.len() ==> image(#[trigger] raw.functions[i], public.functions[i])
}

pub fn observe(m: &mut TargetModule)
    ensures observes(*old(m), *final(m))
{
    for i in 0..m.functions.len()
        invariant
            m.constants == old(m).constants, m.unbound_exports == old(m).unbound_exports,
            m.functions.len() == old(m).functions.len(),
            forall|k: int| 0 <= k < i ==> image(old(m).functions[k], #[trigger] m.functions[k]),
            forall|k: int| i <= k < m.functions.len() ==> (#[trigger] m.functions[k]) == old(m).functions[k],
    {
        project(&mut m.functions[i].body);
    }
}

}
