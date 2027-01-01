use crate::language::*;
use crate::jobs::*;
use crate::histories::*;
use vstd::prelude::*;

verus! {

// A direct effect accounts for the running block. Work it schedules will
// have its own entry in the history, with its own captured cell and operand.
pub enum Writes { None, Capture, Argument, Fresh }

pub open spec fn summary(a: Action) -> Writes {
    match a {
        Action::Store(_) | Action::Update(..) => Writes::Capture,
        Action::Enter(..) => Writes::Fresh,
        Action::ThroughAlias(_) => Writes::Argument,
        _ => Writes::None,
    }
}

pub open spec fn covers(kind: Writes, c: Cell, v: Data, live: Store, place: Cell) -> bool {
    match kind {
        Writes::None => false,
        Writes::Fresh => place == crate::allocation::fresh(live),
        Writes::Capture => place == c,
        Writes::Argument => v matches Data::Field(_, ref_, _) && *ref_ == Data::Atom(Atom::Alias(place)),
    }
}

pub proof fn direct(a: Action, c: Cell, h: Heap, v: Data, id: nat, live: Store)
    ensures a.effect(c, h, v, id, live).write matches Some(w) ==> covers(summary(a), c, v, live, w.place.address(live))
{
    match a {
        Action::Compute(op, _, _) | Action::Update(op, _, _) => {
            if let Data::Atom(y) = v {
                match op.apply(c.read(h), y) {
                    Ok(_) => (),
                    Err(_) => (),
                }
            }
        },
        _ => (),
    }
}

pub open spec fn touches(p: Source, s: State, c: Cell) -> bool {
    let j = s.ready[0];
    let b = p.code[j.call.pc as int];
    covers(summary(b.action), j.call.cell, b.operand.eval(j.frame(s.heap)), s.store, c)
}

pub open spec fn wrote(p: Source, xs: History, c: Cell, i: int) -> bool {
    &&& 0 <= i < xs.len()
    &&& xs[i] == Input::Run
    &&& replay(p.header, guest(p), xs.take(i)) matches Some((_, s)) && touches(p, s, c)
}

pub proof fn origin(p: Source, xs: History, c: Cell, a: Step)
    requires typed(p), replay(p.header, guest(p), xs) == Some(a),
        a.1.heap.contains_key(c)
    ensures exists |i: int| #[trigger] wrote(p, xs, c, i)
    decreases xs.len()
{
    reveal(crate::simulation::execute);
    if xs.len() > 0 {
        let pre = xs.drop_last();
        let s = replay(p.header, guest(p), pre).unwrap();
        if s.1.heap.contains_key(c) {
            origin(p, pre, c, s);
            let k = choose |i: int| #[trigger] wrote(p, pre, c, i);
            assert(pre.take(k) =~= xs.take(k));
            assert(wrote(p, xs, c, k));
        } else {
            let j = s.1.ready[0];
            let b = p.code[j.call.pc as int];
            direct(b.action, j.call.cell, s.1.heap, b.operand.eval(j.frame(s.1.heap)), s.1.issued, s.1.store);
            assert(source_effect(p, j, s.1.heap, s.1.issued, s.1.store).write matches Some(w) && w.place.address(s.1.store) == c);
            assert(wrote(p, xs, c, xs.len() - 1));
        }
    }
}

}
