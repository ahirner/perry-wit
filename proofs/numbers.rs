verus! {
impl<N, H, F, C> Form<N, H, F, C> {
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
