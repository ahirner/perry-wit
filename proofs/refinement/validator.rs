use crate::data::{Hir, Mir};
use crate::source;
use crate::target::{self, Pc};
use crate::trace::{self, Event};
use vstd::prelude::*;

verus! {

pub open spec fn corresponds(h: Hir, m: Mir) -> bool {
    &&& source::supported(h)
    &&& h.symbol == m.symbol
    &&& h.params.len() == m.inputs.len()
    &&& target::interpret(m) is Some
    &&& {
        let s = source::interpret(h).unwrap();
        let t = target::interpret(m).unwrap();
        t.pc == Pc::Returned(s.returned.unwrap()) && t.code == s.code
    }
}

pub open spec fn agrees(h: Hir, m: Mir, input: Seq<bool>) -> bool {
    source::result(h, input) == target::result(m, input)
    && target::result(m, input).shape() == source::result_type(h)
}

pub proof fn sound(h: Hir, m: Mir, input: Seq<bool>)
    requires corresponds(h, m), input.len() == h.params.len()
    ensures target::well_formed(m), agrees(h, m, input)
{
    let code = source::interpret(h).unwrap().code;
    source::type_safety(h, input);
    trace::preservation(code, input, h.params.len());
}

fn matching(a: &Vec<Event>, b: &Vec<Event>) -> (ok: bool)
    ensures ok == (a@ == b@)
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i
    {
        if !a[i].same(&b[i]) { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub fn validate(h: &Hir, m: &Mir) -> (ok: bool)
    ensures
        ok == corresponds(*h, *m),
        ok ==> source::supported(*h) && target::well_formed(*m),
        ok ==> forall|input: Seq<bool>| input.len() == h.params.len() ==>
            #[trigger] agrees(*h, *m, input),
{
    if h.symbol != m.symbol || h.params.len() != m.inputs.len() { return false; }
    let Some(s) = source::interpret_hir(h) else { return false; };
    let Some(result) = s.returned else { return false; };
    if result >= s.code.len() || trace::check(&s.code, h.params.len()).is_none() {
        return false;
    }
    let Some(t) = target::interpret_mir(m) else { return false; };
    if !matches!(t.pc, Pc::Returned(i) if i == result) { return false; }
    if !matching(&s.code, &t.code) { return false; }
    assert forall|input: Seq<bool>| input.len() == h.params.len()
        implies #[trigger] agrees(*h, *m, input) by {
        sound(*h, *m, input);
    }
    true
}

}
