verus! {
use crate::form::{holds_all, within};
broadcast use { crate::form::laws::constants, crate::form::laws::alone, laws::filled, laws::kept };
use laws::binds;
mod laws {
    use vstd::prelude::*;
    use crate::{adapters::Ty, form::{Content, admits, holds_all}};
    pub(crate) open spec fn known(inputs: Seq<Ty>, spread: Option<usize>) -> int { match spread { Some(at) => at as int, None => inputs.len() as int } }
    pub(crate) open spec fn among(inputs: Seq<Ty>, from: int, v: Content) -> bool { exists |k: int| from <= k < inputs.len() && admits(#[trigger] inputs[k], v) }
    /// Whether a call with these inputs can pass `args`.
    pub(crate) open spec fn passes(inputs: Seq<Ty>, spread: Option<usize>, args: Seq<Content>) -> bool {
        let known = known(inputs, spread);
        &&& known <= args.len() && (spread is None ==> args.len() == known)
        &&& forall |i: int| 0 <= i < known ==> admits(#[trigger] inputs[i], args[i])
        &&& forall |i: int| known <= i < args.len() ==> among(inputs, known, #[trigger] args[i])
    }
    pub(crate) open spec fn argument(args: Seq<Content>, p: int) -> Content { if p < args.len() { args[p] } else { Content::Undefined } }
    /// Each parameter admits every argument that can reach it, and the rest admits the others.
    pub(crate) closed spec fn binds(inputs: Seq<Ty>, spread: Option<usize>, width: nat, out: Seq<Ty>) -> bool {
        &&& out.len() >= width
        &&& forall |args: Seq<Content>, p: int| #![trigger passes(inputs, spread, args), out[p]] passes(inputs, spread, args) && 0 <= p < width ==> admits(out[p], argument(args, p))
        &&& forall |args: Seq<Content>, p: int| #![trigger passes(inputs, spread, args), args[p]] passes(inputs, spread, args) && width <= p < args.len() ==> among(out, width as int, args[p])
    }
    pub(crate) broadcast proof fn kept(s: Seq<Ty>, n: int, i: int) requires 0 <= i < n <= s.len(), ensures #[trigger] s[i] == (#[trigger] s.subrange(0, n))[i] {}
    pub(crate) broadcast proof fn filled(inputs: Seq<Ty>, spread: Option<usize>, width: nat, out: Seq<Ty>)
        requires ({
            let at = known(inputs, spread);
            0 <= at <= inputs.len() && if at >= width { out == inputs } else {
                &&& out.len() == inputs.len() + width - at
                &&& forall |i: int| 0 <= i < at ==> #[trigger] out[i] == inputs[i]
                &&& forall |i: int| at <= i < width ==> #[trigger] out[i] == out[at]
                &&& forall |i: int| at <= i < inputs.len() ==> out[width + i - at] == #[trigger] inputs[i]
                &&& holds_all(inputs.skip(at), out[at]) && admits(out[at], Content::Undefined)
            }
        }),
        ensures #[trigger] binds(inputs, spread, width, out)
    {
        let at = known(inputs, spread);
        assert forall |args: Seq<Content>, p: int| #![trigger passes(inputs, spread, args), args[p]] passes(inputs, spread, args) && 0 <= p < args.len() implies (p < width ==> admits(out[p], args[p])) && (p >= width ==> among(out, width as int, args[p])) by {
            if p < at { assert(admits(inputs[p], args[p])); } else {
                assert(among(inputs, at, args[p]));
                let k = choose |k: int| at <= k < inputs.len() && admits(#[trigger] inputs[k], args[p]);
                assert(inputs.skip(at)[k - at] == inputs[k]);
                if at < width { assert(out[width + k - at] == inputs[k]); }
            }
        }
        assert forall |args: Seq<Content>, p: int| #![trigger passes(inputs, spread, args), out[p]] passes(inputs, spread, args) && 0 <= p < width implies admits(out[p], argument(args, p)) by {
            if p < args.len() { let _ = args[p]; assert(admits(out[p], args[p])); }
        }
    }
}
}
