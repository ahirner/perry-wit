verus! {
impl TyKind {
    pub(crate) open spec fn denotes(self,id:Ty) -> Values {
        use TyKind::*;
        let at = |class| Values{ present:Some(Bound{class,refinement:Some(id.0)}), ..Values::EMPTY };
        match self {
            Bottom|Never => Values::EMPTY,
            Null|Void => Values{absent:Some(if self is Null {Absence::Null} else {Absence::Undefined}),..Values::EMPTY},
            Open|Union(_)|TypeVar(_) => Values::UNKNOWN,
            Dynamic => Values{present:Some(Bound{class:Class::Dynamic,refinement:None}),absent:Some(Absence::Both),missing:false},
            Scalar(p) => Values{present:Some(Bound{class:Class::Scalar(p),refinement:None}),..Values::EMPTY},
            BooleanLiteral(_) => at(Class::Scalar(Primitive::Boolean)),
            Literal(_) => at(Class::Scalar(Primitive::String)),
            NumberLiteral(n) => at(Class::Scalar(if crate::domain::exact_i32(n) {Primitive::Int32} else {Primitive::Number})),
            Fixed(Aggregate::Record(_))|Indexed{..} => at(Class::Record),
            Func(_)|ClassConstructor(_)|Signature{..} => at(Class::Callable),
            PromiseView | Promise(..) => at(Class::Promise),
            Fixed(Aggregate::Array(_)|Aggregate::Tuple(_)) => at(Class::List),
            _ => at(Class::Other),
        }
    }
}
}
