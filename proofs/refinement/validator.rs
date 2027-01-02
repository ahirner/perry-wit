use crate::data::{Hir, Mir};
use crate::normal::{normalize, values};
use crate::source;
use crate::target::{self, Pc};
use crate::trace;
use vstd::prelude::*;

verus! {

pub open spec fn agrees(h: Hir, m: Mir, input: Seq<bool>) -> bool {
    source::result(h, input) == target::result(m, input)
}

pub open spec fn refines(h: Hir, m: Mir) -> bool {
    &&& source::supported(h)
    &&& target::well_formed(m)
    &&& h.symbol == m.symbol
    &&& h.params.len() == m.inputs.len()
    &&& forall|input: Seq<bool>| input.len() == h.params.len() ==> #[trigger] agrees(h, m, input)
}

pub fn validate(h: &Hir, m: &Mir) -> (ok: bool)
    ensures ok == refines(*h, *m)
{
    let arity = h.params.len();
    if h.symbol != m.symbol || arity != m.inputs.len() { return false; }
    let Some(s) = source::interpret_hir(h) else { return false; };
    let Some(i) = s.output() else { return false; };
    let Some(source) = normalize(&s.code, arity) else { return false; };
    let Some(t) = target::interpret_mir(m) else { return false; };
    let Pc::Returned(j) = t.pc else { return false; };
    let Some(target) = normalize(&t.code, arity) else { return false; };
    if j >= target.len() { return false; }
    proof {
        let (a, b) = (source@[i as int], target@[j as int]);
        if refines(*h, *m) {
            assert forall|input: Seq<bool>| input.len() == arity implies
                #[trigger] a.eval(input) == b.eval(input) by { assert(agrees(*h, *m, input)); }
            a.unique(&b, arity as int);
        }
    }
    source[i].same(&target[j])
}

}
