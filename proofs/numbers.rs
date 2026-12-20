verus! {
pub(crate) open spec fn scalar_kind(k: Option<ValueKind>) -> bool {
    matches!(k, Some(ValueKind::Number | ValueKind::Boolean | ValueKind::String | ValueKind::BigInt))
}

pub(crate) open spec fn comparison(a: Option<ValueKind>, b: Option<ValueKind>, loose: bool) -> Option<ScalarEquality> {
    use ScalarEquality::*;
    if !scalar_kind(a) || !scalar_kind(b) { None }
    else if a == b { Some(SameKind) } else { Some(if loose { Numeric } else { Unequal }) }
}

impl<N, H, F, C> Form<N, H, F, C> {
    pub(crate) open spec fn observation(self, out: Option<ValueClass>) -> bool {
        use crate::{ValueKind as K, json::{Absent, TypeOf as T, kind::*}};
        let shows = |layout: Option<K>, raw: u32, tag: T, name: &str, truth: Option<bool>|
            out matches Some(v) && self.direct() == layout && out == ValueClass::from_tag(raw)
                && v.type_of() == tag && tag.name() == name && v.constant_truth() == truth;
        &&& self.direct() matches Some(k) ==> k.class() == out && k.scalar().is_some() == scalar_kind(Some(k))
        &&& match self {
            Self::Number | Self::NumberLiteral(_) | Self::Int32 => shows(Some(K::Number), NUMBER, T::Number, "number", None)
                && out == ValueClass::from_tag(INT64) && out == ValueClass::from_tag(UINT64),
            Self::Boolean | Self::BooleanLiteral(_) => shows(Some(K::Boolean), BOOLEAN, T::Boolean, "boolean", None),
            Self::String | Self::Literal(_) => shows(Some(K::String), STRING, T::String, "string", None),
            Self::BigInt => shows(Some(K::BigInt), BIGINT, T::BigInt, "bigint", None),
            Self::Func(_) => shows(Some(K::Callable), FUNCTION, T::Function, "function", Some(true)),
            Self::ClassConstructor(_) => shows(None, FUNCTION, T::Function, "function", Some(true)),
            Self::Void => shows(None, UNDEFINED, T::Undefined, "undefined", Some(false)) && out == ValueClass::from_tag(ABSENT)
                && Absent::from_json(UNDEFINED) == Some(Absent::Undefined) && Absent::from_json(ABSENT) == Some(Absent::Omitted),
            Self::Null => shows(None, NULL, T::Object, "object", Some(false)) && Absent::from_json(NULL) == Some(Absent::Null),
            Self::Symbol => shows(None, SYMBOL, T::Symbol, "symbol", Some(true)),
            Self::Object { .. } | Self::Tuple(_) | Self::ClassInst(_) | Self::Regex(_) =>
                shows(None, OBJECT, T::Object, "object", Some(true)),
            _ if self.array() => shows(None, ARRAY, T::Object, "object", Some(true)),
            _ => self.direct().is_none() && out.is_none(),
        }
    }
    pub(crate) open spec fn array_cell(self) -> bool {
        matches!(self, Self::Cell { kind: CellKind::Array|CellKind::LocalArray, .. })
    }
    pub(crate) open spec fn array(self) -> bool {
        self is Array || self.array_cell()
    }
}

pub(crate) open spec fn builtins<N, H, F, C>(get: spec_fn(Ty) -> Option<Form<N, H, F, C>>) -> bool {
    &&& get(Ty::BOTTOM) == Some(Form::Bottom)
    &&& get(Ty::OPEN) == Some(Form::Open)
    &&& get(Ty::DYNAMIC) == Some(Form::Dynamic)
    &&& get(Ty::NEVER) == Some(Form::Never)
    &&& get(Ty::VOID) == Some(Form::Void)
    &&& get(Ty::NULL) == Some(Form::Null)
    &&& get(Ty::BOOLEAN) == Some(Form::Boolean)
    &&& get(Ty::NUMBER) == Some(Form::Number)
    &&& get(Ty::INT32) == Some(Form::Int32)
    &&& get(Ty::STRING) == Some(Form::String)
}

pub(crate) open spec fn initial<N, H, F, C>(x: Seq<Form<N, H, F, C>>) -> bool {
    &&& builtins(|t: Ty| if t.0 < x.len() { Some(x[t.0 as int]) } else { None })
    &&& Ty::BIGINT.0 < x.len() && x[Ty::BIGINT.0 as int] == Form::BigInt
    &&& Ty::SYMBOL.0 < x.len() && x[Ty::SYMBOL.0 as int] == Form::Symbol
    &&& Ty::TIMER.0 < x.len() && x[Ty::TIMER.0 as int] == Form::Timer
    &&& Ty::BOXED_REASON.0 < x.len() && x[Ty::BOXED_REASON.0 as int] == Form::BoxedReason
    &&& Ty::DYNAMIC_ARRAY.0 < x.len() && x[Ty::DYNAMIC_ARRAY.0 as int] == Form::Array(Ty::DYNAMIC)
}

}
