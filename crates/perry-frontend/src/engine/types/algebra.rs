use super::{
    Ty,
    records::{self, Structure},
};
use crate::engine::sorted::search;
use perry_mir::ValueKind;
#[cfg(verus_keep_ghost)]
use {
    crate::{admission::*, lattice::*, records_spec::*},
    vstd::prelude::*,
};

impl Ty {
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>
        ensures out.is_none() <==> separated(self,other),
            out.is_some() ==> forall|T:spec_fn(Ty)->ISet<Observation>|
                #[trigger] exact_extrema(T,self,other,out.unwrap()),
    ))]
    fn join_extrema(self, other: Self) -> Option<Self> {
        match (self, other) {
            (a, b) if a == b => Some(a),
            (Self::BOTTOM, t) | (t, Self::BOTTOM) => Some(t),
            (Self::NEVER, t) | (t, Self::NEVER) => Some(t),
            (Self::OPEN, _) | (_, Self::OPEN) => Some(Self::OPEN),
            (Self::DYNAMIC, _) | (_, Self::DYNAMIC) => Some(Self::DYNAMIC),
            _ => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires canonical(types),numeric(types,a),numeric(types,b),
    ensures hull(types,a,b,out),
))]
pub(super) fn join_number<T: Structure>(types: &T, a: Ty, b: Ty) -> Ty {
    proof! {broadcast use numeric_precision;}
    if let Some(joined) = a.join_extrema(b) {
        proof! {extreme(types,a,b,joined);}
        joined
    } else if types.inspect(a).fits_int32() && types.inspect(b).fits_int32() {
        Ty::INT32
    } else {
        Ty::NUMBER
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires canonical(types),types.valid(a),types.valid(b),
    ensures out.is_none()==structural(types,a,b),
        out.is_some() ==> atomic(types,a,b,out.unwrap()),
))]
fn immediate<T: Structure>(types: &T, a: Ty, b: Ty) -> Option<Ty> {
    if let Some(joined) = a.join_extrema(b) {
        proof! {extreme(types,a,b,joined);}
        Some(joined)
    } else if matches!(types.inspect(a).scalar(), Some(ValueKind::Number))
        && matches!(types.inspect(b).scalar(), Some(ValueKind::Number))
    {
        Some(join_number(types, a, b))
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const MAX_TYPE_DEPTH: u8 = 16;

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    Plain,
    Bounded,
    Reasons,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires canonical(old(types)),old(types).valid(a),old(types).valid(b),
    ensures merged(old(types),final(types),a,b,mode,out),
    decreases 2*a.0+1,
))]
pub(super) fn merge<T: Structure>(types: &mut T, a: Ty, b: Ty, mode: Mode) -> (Ty, bool) {
    if let Some(joined) = immediate(types, a, b) {
        return (joined, false);
    }
    let joined = if mode == Mode::Reasons {
        super::unions::union(types, &[a, b])
    } else if let Some(record) = records::join_records(types, a, b) {
        record
    } else {
        types.combine(a, b)
    };
    let result = if mode == Mode::Plain {
        (joined, false)
    } else {
        let prior = types.nesting(a);
        let depth = types.nesting(joined);
        if prior > 0
            && depth > prior
            && search(types.alternatives_of(&joined), a).is_err()
            && types.encloses(joined, a)
        {
            (Ty::OPEN, true)
        } else if joined != b && depth > MAX_TYPE_DEPTH {
            (Ty::OPEN, false)
        } else {
            (joined, false)
        }
    };
    proof! {
        assert(limited(types,a,b,joined,mode,result));
        assert(covers_both(types,a,b,joined));
    }
    result
}

#[cfg_attr(verus_keep_ghost, derive(Structural))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    Inferred,
    Result,
    Storage,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires canonical(types),types.valid(expected),types.valid(actual),
    ensures admitted(types,expected,actual,context,out),
))]
pub(super) fn accepts<T: Structure>(
    types: &T,
    expected: Ty,
    actual: Ty,
    context: Context,
) -> Option<bool> {
    use super::Form;
    if expected == actual || actual == Ty::NEVER {
        return Some(true);
    }
    if expected == Ty::DYNAMIC {
        return Some(context != Context::Storage);
    }
    let wanted = types.inspect(expected).scalar();
    let source = types.inspect(actual);
    let given = source.scalar()?;
    if wanted.is_none() && expected != Ty::NEVER {
        return None;
    }
    if context == Context::Storage
        || (context == Context::Inferred
            && matches!(source, Form::BooleanLiteral(_) | Form::NumberLiteral(_)))
    {
        return Some(false);
    }
    if wanted == Some(ValueKind::Number) && given == ValueKind::Number {
        let joined = join_number(types, expected, actual);
        proof! {
            crate::laws::absorbs(types,expected,actual,joined);
            numeric_precision(types,actual,expected);
        }
        return Some(joined == expected);
    }
    let wide = source.widened(actual);
    proof! {
        widening(types,actual,wide);
        if numeric(types,expected) && numeric(types,actual) {numeric_precision(types,actual,expected);}
    }
    Some(expected == wide)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires canonical(types),types.valid(wide),types.valid(narrow),
    ensures out ==> included(types,narrow,wide),
        numeric(types,wide) && numeric(types,narrow) ==> out==included(types,narrow,wide),
))]
pub(super) fn covers<T: Structure>(types: &T, wide: Ty, narrow: Ty) -> bool {
    let options = types.alternatives_of(&wide);
    let inputs = types.alternatives_of(&narrow);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=inputs.len(),canonical(types),alternatives(types,narrow,inputs@),alternatives(types,wide,options@),
            types.valid(wide),types.valid(narrow),
            forall|j:int| 0<=j<i ==> included(types,#[trigger] inputs@[j],wide),
        decreases inputs.len()-i,
    ))]
    while i < inputs.len() {
        let ty = inputs[i];
        if search(options, ty).is_err() && ty != Ty::NEVER {
            let form = types.inspect(ty);
            let carrier = if form.scalar() == Some(ValueKind::Number) {
                if search(options, Ty::NUMBER).is_ok() {
                    Ty::NUMBER
                } else {
                    Ty::INT32
                }
            } else {
                form.widened(ty)
            };
            proof! {if !(form is Number || form is Int32 || form is NumberLiteral) {widening(types,ty,carrier);}}
            if search(options, carrier).is_err()
                || accepts(types, carrier, ty, Context::Result) != Some(true)
            {
                proof! {
                    if numeric(types,wide) && numeric(types,narrow) {
                        assert(options@==seq![wide] && inputs@==seq![narrow]);
                        assert(options@[0]==wide && inputs@[0]==narrow);
                        assert(options@.contains(wide));
                        numeric_precision(types,narrow,wide);
                    }
                }
                return false;
            }
            proof! {member(types,wide,options@,carrier);}
        }
        proof! {if options@.contains(ty) {member(types,wide,options@,ty);}}
        i += 1;
    }
    proof! {covered(types,wide,narrow,inputs@);}
    true
}
