//! Built-in expression, method, property, and constructor typing over dense `Ty`.
use super::types::{Ty, TyKind, TypeTable};
use crate::engine::types::WitView;
use crate::{
    Absence,
    collections::{CollectionViewKind, IteratorMethod},
    shapes::{self, Declarations},
    source::CollectionKind,
};
use perry_hir::ir::{BinaryOp, Expr, LogicalOp};
use perry_mir::{BinaryKind, Intrinsic, ValueKind as Kind};
use pliron::context::Context;

pub(crate) const URL_STRING_FIELDS: &[&str] = &[
    "href", "protocol", "pathname", "username", "password", "hash", "search", "host", "hostname",
    "port", "origin",
];

pub(crate) const SETTLED: &str = "PromiseSettledResult";

pub(super) fn native_kind(ctx: &Context, decls: &Declarations<'_>, kind: TyKind) -> Option<Kind> {
    let TyKind::Named(name) = kind else {
        return None;
    };
    if !decls.unshadowed(name) {
        return None;
    }
    Kind::builtin(name.get(ctx))
}

pub(super) fn typed_array(ctx: &Context, decls: &Declarations<'_>, kind: TyKind) -> Option<Kind> {
    native_kind(ctx, decls, kind).filter(|kind| kind.typed_array().is_some())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GeneratorKind {
    Sync,
    Async,
}

impl GeneratorKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Sync => "Generator",
            Self::Async => "AsyncGenerator",
        }
    }

    pub(crate) fn from_name(name: &str) -> Option<Self> {
        match name {
            "Generator" => Some(Self::Sync),
            "AsyncGenerator" => Some(Self::Async),
            _ => None,
        }
    }
}

pub(crate) fn generator(
    ctx: &Context,
    decls: &Declarations<'_>,
    types: &TypeTable,
    ty: Ty,
) -> Option<(GeneratorKind, Ty)> {
    let TyKind::Generic { base, args } = types.kind(ty) else {
        return None;
    };
    let kind = GeneratorKind::from_name(base.get(ctx))?;
    decls.unshadowed(base).then(|| {
        (
            kind,
            types.ty_slice(args).first().copied().unwrap_or(Ty::DYNAMIC),
        )
    })
}

fn sequence_element(
    ctx: &Context,
    decls: &Declarations<'_>,
    types: &mut TypeTable,
    ty: Ty,
    position: Option<usize>,
) -> Option<Ty> {
    let layout = shapes::generics::Resolver::new(ctx, decls, types).structure(ty)?;
    match types.kind(layout) {
        TyKind::Array(element) => Some(element),
        TyKind::Tuple(items) => Some(match position {
            Some(i) => types.ty_slice(items).get(i).copied().unwrap_or(Ty::VOID),
            None => types.union_span(items),
        }),
        _ => None,
    }
}

pub(crate) fn iterated_element(
    ctx: &Context,
    decls: &Declarations<'_>,
    types: &mut TypeTable,
    ty: Ty,
) -> Option<Ty> {
    let (ty, _) = types.strip_nullish(ty);
    if let Some(element) = sequence_element(ctx, decls, types, ty, None) {
        return Some(element);
    }
    match types.kind(ty) {
        TyKind::Dynamic => Some(Ty::DYNAMIC),
        TyKind::String => Some(Ty::STRING),
        TyKind::Union(span) => {
            let mut elems = Vec::new();
            for id in types.items(span) {
                elems.push(iterated_element(ctx, decls, types, types[id])?);
            }
            (!elems.is_empty()).then(|| types.union(&elems))
        }
        TyKind::Literal(_) => Some(Ty::STRING),
        kind if typed_array(ctx, decls, kind).is_some() => Some(Ty::NUMBER),
        TyKind::Generic { base, args } => {
            let name = base.get(ctx);
            let arguments = types.ty_slice(args);
            if name == "Iterable" && decls.unshadowed(base) {
                return arguments.first().copied();
            }
            if let Some((GeneratorKind::Sync, yielded)) = generator(ctx, decls, types, ty) {
                return Some(yielded);
            }
            if let Some(method) = IteratorMethod::from_array_name(name)
                && let &[element] = arguments
            {
                return Some(
                    method
                        .project([Ty::NUMBER, element])
                        .materialize(std::convert::identity, |pair| types.tuple(&pair)),
                );
            }
            let view = CollectionViewKind::from_type_name(name).or_else(|| {
                CollectionKind::from_type_name(name).map(CollectionKind::default_view)
            })?;
            let fields = view.source().entry(arguments)?.key_value();
            Some(
                view.project(fields)
                    .materialize(std::convert::identity, |fields| types.tuple(&fields)),
            )
        }
        _ => None,
    }
}

pub(crate) fn iterator_view(
    ctx: &Context,
    types: &mut TypeTable,
    source: Ty,
    method: IteratorMethod,
) -> Option<Ty> {
    let (source, _) = types.strip_nullish(source);
    match types.kind(source) {
        TyKind::Array(elem) => {
            let name = shapes::TypeName::new(ctx, method.array_kind().name().into());
            Some(types.generic(name, &[elem]))
        }
        TyKind::Generic { base, args } => {
            let kind = CollectionKind::from_type_name(base.get(ctx))?;
            let name = shapes::TypeName::new(ctx, method.view(kind).type_name().into());
            match (kind, types.ty_slice(args)) {
                (CollectionKind::Map, &[k, v]) => Some(types.generic(name, &[k, v])),
                (CollectionKind::Set, &[v, ..]) => Some(types.generic(name, &[v])),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn native_ty(ctx: &Context, types: &mut TypeTable, kind: Kind) -> Ty {
    match kind {
        Kind::String => Ty::STRING,
        Kind::Number => Ty::NUMBER,
        Kind::Boolean => Ty::BOOLEAN,
        Kind::BigInt => Ty::BIGINT,
        other => types.named(ctx, other.label()),
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Binary {
    Arithmetic(BinaryKind, Intrinsic),
    Power,
    Bitwise(Intrinsic),
}

impl From<BinaryOp> for Binary {
    fn from(op: BinaryOp) -> Self {
        match op {
            BinaryOp::Add => Self::Arithmetic(BinaryKind::Add, Intrinsic::JsonAdd),
            BinaryOp::Sub => Self::Arithmetic(BinaryKind::Sub, Intrinsic::JsonSub),
            BinaryOp::Mul => Self::Arithmetic(BinaryKind::Mul, Intrinsic::JsonMul),
            BinaryOp::Div => Self::Arithmetic(BinaryKind::Div, Intrinsic::JsonDiv),
            BinaryOp::Mod => Self::Arithmetic(BinaryKind::Rem, Intrinsic::JsonRem),
            BinaryOp::Pow => Self::Power,
            BinaryOp::BitAnd => Self::Bitwise(Intrinsic::BitAnd),
            BinaryOp::BitOr => Self::Bitwise(Intrinsic::BitOr),
            BinaryOp::BitXor => Self::Bitwise(Intrinsic::BitXor),
            BinaryOp::Shl => Self::Bitwise(Intrinsic::ShiftLeft),
            BinaryOp::Shr => Self::Bitwise(Intrinsic::ShiftRight),
            BinaryOp::UShr => Self::Bitwise(Intrinsic::ShiftRightUnsigned),
        }
    }
}

impl Binary {
    fn concatenates(self) -> bool {
        matches!(self, Self::Arithmetic(BinaryKind::Add, _))
    }

    pub(crate) fn hint(self) -> &'static str {
        if self.concatenates() {
            "default"
        } else {
            "number"
        }
    }

    pub(crate) fn result(self, types: &mut TypeTable, operands: [Ty; 2]) -> Ty {
        if self.concatenates()
            && operands
                .iter()
                .any(|&t| types.kind(t).scalar() == Some(Kind::String))
        {
            return Ty::STRING;
        }
        if operands.contains(&Ty::BOTTOM) {
            return Ty::BOTTOM;
        }
        if let Self::Bitwise(_) = self {
            return if operands == [Ty::BIGINT; 2] {
                Ty::BIGINT
            } else {
                Ty::NUMBER
            };
        }
        if operands.contains(&Ty::DYNAMIC) {
            return if !self.concatenates()
                && operands
                    .iter()
                    .any(|&ty| matches!(types.widened(ty), Ty::NUMBER | Ty::INT32))
            {
                Ty::NUMBER
            } else {
                Ty::DYNAMIC
            };
        }
        let bigint = operands
            .iter()
            .all(|t| types.alternatives(t).contains(&Ty::BIGINT));
        let string = self.concatenates()
            && operands.iter().any(|t| {
                types.alternatives(t).iter().any(|&item| {
                    types.kind(item).scalar() == Some(Kind::String)
                        || matches!(types.kind(*t), TyKind::Union(_))
                            && types.kind(item).scalar().is_none()
                            && !matches!(item, Ty::NULL | Ty::VOID | Ty::OPEN | Ty::BOTTOM)
                })
            });
        if bigint {
            // With two optional operands both may be absent, in which case the result is a number.
            if string {
                types.union(&[Ty::NUMBER, Ty::STRING, Ty::BIGINT])
            } else if operands.contains(&Ty::BIGINT) {
                Ty::BIGINT
            } else {
                types.union(&[Ty::NUMBER, Ty::BIGINT])
            }
        } else if string {
            types.union(&[Ty::NUMBER, Ty::STRING])
        } else {
            Ty::NUMBER
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum IntrinsicInput<'h> {
    Number(&'h Expr),
    Length(Option<&'h Expr>),
    CoerceNumber(&'h Expr),
    Dynamic(Option<&'h Expr>),
    Display(&'h Expr),
    Required(&'h Expr, Kind, &'static str),
    Literal(&'h str),
    /// An error's message: absent when missing or undefined, else its string.
    ErrorMessage(Option<&'h Expr>),
}

/// The test on a number that `op`, a `Number` predicate that converts no other value, runs on a
/// number operand.
pub(crate) fn number_predicate(op: perry_mir::Intrinsic) -> Option<perry_mir::Intrinsic> {
    use perry_mir::Intrinsic::*;
    Some(match op {
        JsonIsNaN => NumberIsNaN,
        JsonIsFinite => NumberIsFinite,
        JsonIsInteger => NumberIsInteger,
        JsonIsSafeInteger => NumberIsSafeInteger,
        _ => return None,
    })
}

pub(crate) fn hir_intrinsic<'h>(
    expr: &'h Expr,
    builtin: bool,
) -> Option<(
    perry_mir::Intrinsic,
    impl Iterator<Item = IntrinsicInput<'h>>,
)> {
    use IntrinsicInput::*;
    use perry_mir::Intrinsic;
    macro_rules! recipes {
        (@args) => { [None; 3] };
        (@args $a:expr) => { [Some($a), None, None] };
        (@args $a:expr, $b:expr) => { [Some($a), Some($b), None] };
        (@args $a:expr, $b:expr, $c:expr) => { [Some($a), Some($b), Some($c)] };
        ($( $pattern:pat $(if $guard:expr)? => $op:ident ( $($input:expr),* ); )*) => {
            match expr {
                $($pattern $(if $guard)? => (
                    Intrinsic::$op,
                    recipes!(@args $($input),*),
                ),)*
                _ => return None,
            }
        };
    }
    let json = |expr| Dynamic(Some(expr));
    let string = |expr| Required(expr, Kind::String, "a string");
    let optional_string = |value: Option<&'h Expr>| match value {
        None | Some(Expr::Undefined) => Literal(""),
        Some(expr) => string(expr),
    };
    let (op, inputs) = recipes! {
        Expr::NativeMethodCall { module, method, args, .. }
            if module == "util/types" && method == "isArrayBufferView" && args.len() == 1
            => JsonIsView(Dynamic(args.first()));
        Expr::NativeMethodCall { module, method, args, .. }
            if module == "util/types" && method == "isUint8Array" && args.len() == 1
            => JsonIsBytes(Dynamic(args.first()));
        Expr::New { class_name, args, .. } if builtin && class_name == "WeakMap" && args.is_empty()
            => WeakNew();
        Expr::New { class_name, args, .. } if builtin && class_name == "WeakSet" && args.is_empty()
            => WeakSetNew();
        Expr::New { class_name, args, .. } if builtin && class_name == "ArrayBuffer"
            => BufferNew(Length(args.first()));
        Expr::New { class_name, args, .. } if builtin && class_name == "SuppressedError"
            => SuppressedNew(Dynamic(args.first()), Dynamic(args.get(1)), ErrorMessage(args.get(2)));
        Expr::ArrayIsArray(v) => JsonIsArray(json(v));
        Expr::ObjectDefineProperty(o, k, d) => JsonDefineProperty(json(o), json(k), json(d));
        Expr::SymbolNew(v) => SymbolNew(Dynamic(v.as_deref()));
        Expr::SymbolDescription(v) => SymbolDescription(json(v));
        Expr::SymbolKeyFor(v) => SymbolKeyFor(json(v));
        Expr::ObjectCreate(v, None) => JsonCreate(json(v));
        Expr::ObjectCreate(v, Some(d)) => JsonCreateWith(json(v), json(d));
        Expr::ObjectDefineProperties(v, d) => JsonDefineProperties(json(v), json(d));
        Expr::ObjectGetPrototypeOf(v) => JsonGetPrototype(json(v));
        Expr::ObjectCoerce(v) => JsonToObject(json(v));
        Expr::ObjectSetPrototypeOf(v, p) => JsonSetPrototype(json(v), json(p));
        Expr::ObjectIsExtensible(v) => JsonIsExtensible(json(v));
        Expr::ObjectIsSealed(v) => JsonIsSealed(json(v));
        Expr::ObjectIsFrozen(v) => JsonIsFrozen(json(v));
        Expr::ReflectDefineProperty { target, key, descriptor } => JsonReflectDefineProperty(json(target), json(key), json(descriptor));
        Expr::ReflectDelete { target, key } => JsonReflectDelete(json(target), json(key));
        Expr::ReflectSetPrototypeOf { target, proto } => JsonReflectSetPrototype(json(target), json(proto));
        Expr::ObjectGetOwnPropertyDescriptors(v) => JsonDescriptors(json(v));
        Expr::ReflectOwnKeys(v) => JsonOwnKeys(json(v));
        Expr::ObjectGetOwnPropertyDescriptor(v, k) => JsonDescriptor(json(v), json(k));
        Expr::ObjectGetOwnPropertyNames(v) => JsonNames(json(v));
        Expr::ObjectGetOwnPropertySymbols(v) => JsonSymbols(json(v));
        Expr::MathExp(x) => MathExp(Number(x));
        Expr::MathExpm1(x) => MathExpm1(Number(x));
        Expr::MathLog(x) => MathLog(Number(x));
        Expr::MathLog1p(x) => MathLog1p(Number(x));
        Expr::MathLog2(x) => MathLog2(Number(x));
        Expr::MathLog10(x) => MathLog10(Number(x));
        Expr::MathCbrt(x) => MathCbrt(Number(x));
        Expr::MathSin(x) => MathSin(Number(x));
        Expr::MathCos(x) => MathCos(Number(x));
        Expr::MathTan(x) => MathTan(Number(x));
        Expr::MathAsin(x) => MathAsin(Number(x));
        Expr::MathAcos(x) => MathAcos(Number(x));
        Expr::MathAtan(x) => MathAtan(Number(x));
        Expr::MathSinh(x) => MathSinh(Number(x));
        Expr::MathCosh(x) => MathCosh(Number(x));
        Expr::MathTanh(x) => MathTanh(Number(x));
        Expr::MathAsinh(x) => MathAsinh(Number(x));
        Expr::MathAcosh(x) => MathAcosh(Number(x));
        Expr::MathAtanh(x) => MathAtanh(Number(x));
        Expr::MathAtan2(y, x) => MathAtan2(Number(y), Number(x));
        Expr::MathPow(base, exponent) => MathPow(Number(base), Number(exponent));
        Expr::MathSign(v) => MathSign(Number(v));
        Expr::MathFloor(v) => MathFloor(Number(v));
        Expr::MathCeil(v) => MathCeil(Number(v));
        Expr::MathTrunc(v) => MathTrunc(Number(v));
        Expr::MathAbs(v) => MathAbs(Number(v));
        Expr::MathRound(v) => MathRound(Number(v));
        Expr::MathSqrt(v) => MathSqrt(Number(v));
        Expr::MathImul(a, b) => MathImul(Number(a), Number(b));
        Expr::MathClz32(v) => MathClz32(Number(v));
        Expr::MathF16round(v) => MathF16round(Number(v));
        Expr::MathFround(v) => MathFround(Number(v));
        Expr::IsNaN(v) => NumberIsNaN(CoerceNumber(v));
        Expr::IsFinite(v) => NumberIsFinite(CoerceNumber(v));
        Expr::NumberIsNaN(v) => JsonIsNaN(json(v));
        Expr::NumberIsFinite(v) => JsonIsFinite(json(v));
        Expr::NumberIsInteger(v) => JsonIsInteger(json(v));
        Expr::NumberIsSafeInteger(v) => JsonIsSafeInteger(json(v));
        Expr::MathRandom => MathRandom();
        Expr::DateNow => DateNow();
        Expr::DateParse(v) => DateParse(string(v));
        Expr::Atob(v) => Atob(Display(v));
        Expr::Btoa(v) => Btoa(Display(v));
        Expr::ParseFloat(v) => ParseFloat(Display(v));
        Expr::EncodeURIComponent(v) => EncodeUriComponent(string(v));
        Expr::EnvGet(name) => EnvGet(Literal(name));
        Expr::UrlSearchParamsNew(v) => ParamsNew(optional_string(v.as_deref()));
        Expr::UrlGetSearchParams(v) => UrlSearchParams(Required(v, Kind::Url, "a URL"));
        Expr::CryptoRandomFillSync { buffer, offset, size }
            if matches!((&**offset, &**size), (Expr::Undefined, Expr::Undefined)) =>
                BytesFillRandom(Required(buffer, Kind::Bytes, "a Uint8Array"));
        Expr::CryptoRandomUUID => RandomUuid();
        Expr::TextEncoderNew => EncoderNew();
    };
    Some((op, inputs.into_iter().flatten()))
}

pub(super) fn signature_result(
    ctx: &Context,
    types: &mut TypeTable,
    kinds: &[perry_mir::SignatureType],
) -> Ty {
    use perry_mir::SignatureType;
    match kinds {
        [] => Ty::VOID,
        [SignatureType::PromiseVoid] => types.promise(Ty::VOID),
        [kind] => signature_value(ctx, types, kind.canonical(ctx)),
        _ => Ty::OPEN,
    }
}

/// The type of the result of intrinsic `op`.
pub(crate) fn intrinsic_result(
    ctx: &Context,
    types: &mut TypeTable,
    op: perry_mir::Intrinsic,
) -> Ty {
    let mut results = op.result_types(ctx);
    match (results.next(), results.next()) {
        (None, _) => Ty::VOID,
        (Some(result), None) => signature_value(ctx, types, result),
        _ => Ty::OPEN,
    }
}

fn signature_value(ctx: &Context, types: &mut TypeTable, value: pliron::r#type::TypeHandle) -> Ty {
    let present = perry_mir::present_type(ctx, value);
    let ty = if let Some(array) = perry_mir::typed::<perry_mir::ArrayType>(ctx, present) {
        let element = signature_value(ctx, types, array.deref(ctx).element());
        types.array(element)
    } else if let Some(record) = perry_mir::typed::<perry_mir::RecordType>(ctx, present) {
        let fields = record.deref(ctx);
        let props = fields
            .fields()
            .expect("intrinsic result record is defined")
            .iter()
            .map(|(name, ty)| {
                let ty = signature_value(ctx, types, *ty);
                types.property(name, ty, false)
            })
            .collect::<Vec<_>>();
        types.object(&props, None)
    } else if let Some(promise) = perry_mir::typed::<perry_mir::PromiseType>(ctx, present) {
        let settled = signature_value(ctx, types, promise.deref(ctx).value());
        types.promise(settled)
    } else {
        match Kind::of(ctx, present) {
            Some(Kind::Json) => Ty::DYNAMIC,
            Some(kind) => native_ty(ctx, types, kind),
            None => Ty::OPEN,
        }
    };
    types.with_absences(ty, perry_mir::absence(ctx, value))
}

pub(crate) fn leaf_expr_type(ctx: &Context, types: &mut TypeTable, expr: &Expr) -> Ty {
    match expr {
        Expr::SymbolNew(_) | Expr::SymbolFor(_) | Expr::WellKnownSymbol(_) => Ty::SYMBOL,
        Expr::ObjectGetOwnPropertySymbols(_) => types.array(Ty::SYMBOL),
        // Each evaluation of a class definition creates its class object, which a test for the
        // class's shared first evaluation therefore never finds.
        Expr::ClassIsFirstEvaluation { .. } => types.boolean_literal(false),
        expr if let Some((op, _)) = hir_intrinsic(expr, false) => {
            signature_result(ctx, types, op.result_kinds())
        }
        Expr::UrlSetPathname { .. } => Ty::STRING,
        _ => {
            use perry_hir::types::Type;
            let ty = perry_hir::analysis::infer_expr_type(expr, &());
            match &ty {
                Type::Boolean
                | Type::Number
                | Type::BigInt
                | Type::Symbol
                | Type::String
                | Type::Null
                | Type::Never
                | Type::Void => types.intern_hir(ctx, &ty, false),
                Type::Named(name) if Kind::builtin(name).is_some() => types.named(ctx, name),
                Type::Array(element) if **element == Type::String => types.array(Ty::STRING),
                _ => Ty::OPEN,
            }
        }
    }
}

fn dict_value_ty(
    ctx: &Context,
    decls: &Declarations<'_>,
    types: &mut TypeTable,
    ty: Ty,
) -> Option<Ty> {
    let (_, val_ty) = crate::shapes::generics::Resolver::new(ctx, decls, types).dictionary(ty)?;
    Some(types.with_absences(val_ty, Absence::Undefined))
}

pub(crate) fn property_type(
    ctx: &Context,
    decls: &Declarations<'_>,
    types: &mut TypeTable,
    source: Ty,
    property: &str,
) -> Option<Ty> {
    let (stripped, _) = types.strip_nullish(source);
    match types.kind(stripped) {
        TyKind::Dynamic | TyKind::Func(_) => Some(Ty::DYNAMIC),
        TyKind::Symbol if property == "description" => {
            Some(types.with_absences(Ty::STRING, Absence::Undefined))
        }
        kind if typed_array(ctx, decls, kind).is_some() && property == "length" => Some(Ty::NUMBER),
        TyKind::Regex(_) if property == "lastIndex" => Some(Ty::NUMBER),
        TyKind::String | TyKind::Literal(_) if property == "length" => Some(Ty::NUMBER),
        kind if property == "length"
            && (matches!(kind, TyKind::Array(_) | TyKind::Tuple(_))
                || matches!(kind, TyKind::Cell { kind, .. } if kind.is_array())) =>
        {
            Some(Ty::NUMBER)
        }
        TyKind::Object { props, index } => {
            let target = types.intern_name(property);
            if let Some(p) = types
                .object_slice(props)
                .iter()
                .find(|p| p.name == target)
                .copied()
            {
                return Some(if p.optional {
                    types.with_absences(p.ty, Absence::Undefined)
                } else {
                    p.ty
                });
            }
            index.map(|idx| types.with_absences(idx, Absence::Undefined))
        }
        kind if let Some((id, gargs)) = kind.nominal() => {
            let base_name = id.get(ctx);
            if let Some(args) = gargs
                && (base_name == "WitInput" || decls.declaration(id).is_none())
            {
                if base_name == "WitInput"
                    && let &[inner] = types.ty_slice(args)
                {
                    let field = property_type(ctx, decls, types, inner, property)?;
                    return Some(types.wit_input(ctx, field));
                }
                if property == "size" && CollectionKind::from_type_name(base_name).is_some() {
                    return Some(Ty::NUMBER);
                }
                if base_name == SETTLED {
                    let arg0 = match types.ty_slice(args) {
                        &[v] => Some(v),
                        _ => None,
                    };
                    return match (property, arg0) {
                        ("status", _) => Some(Ty::STRING),
                        ("value", Some(v)) => Some(types.with_absences(v, Absence::Undefined)),
                        ("reason", _) => {
                            let e = types.named(ctx, "Error");
                            Some(types.with_absences(e, Absence::Undefined))
                        }
                        _ => None,
                    };
                }
            }
            if let Some((ty, optional)) = crate::shapes::generics::Resolver::new(ctx, decls, types)
                .property(stripped, property)
            {
                let ty = if optional {
                    types.with_absences(ty, Absence::Undefined)
                } else {
                    ty
                };
                if let Some(domain) = types.integer_domain(ctx, decls, ty) {
                    return Some(Ty::integer_value(domain));
                }
                return Some(ty);
            }
            if gargs.is_none()
                && let Some(resolved) = decls.foreign_type(ctx, id)
            {
                let rty = types.wit_type(ctx, resolved, WitView::Definition);
                if rty != stripped
                    && let Some(found) = property_type(ctx, decls, types, rty, property)
                {
                    return Some(found);
                }
            }
            dict_value_ty(ctx, decls, types, stripped)
        }
        TyKind::Union(span) => {
            let res: Vec<Ty> = types
                .ty_slice(span)
                .to_vec()
                .into_iter()
                .filter_map(|m| property_type(ctx, decls, types, m, property))
                .collect();
            (!res.is_empty()).then(|| types.union(&res))
        }
        _ => None,
    }
    .or_else(|| {
        let (name, _) = types.kind(stripped).nominal()?;
        if !decls.unshadowed(name) || name.get(ctx) != "URL" {
            return None;
        }
        match property {
            "searchParams" => Some(native_ty(ctx, types, Kind::SearchParams)),
            field if URL_STRING_FIELDS.contains(&field) => Some(Ty::STRING),
            _ => None,
        }
    })
}

pub(crate) fn index_type(
    ctx: &Context,
    decls: &Declarations<'_>,
    types: &mut TypeTable,
    object: Ty,
    position: Option<usize>,
) -> Option<Ty> {
    let (stripped, _) = types.strip_nullish(object);
    if let Some(element) = sequence_element(ctx, decls, types, stripped, position) {
        return Some(element);
    }
    match types.kind(stripped) {
        TyKind::Dynamic | TyKind::Func(_) => Some(Ty::DYNAMIC),
        TyKind::String => Some(Ty::STRING),
        kind if typed_array(ctx, decls, kind).is_some() => {
            Some(types.with_absences(Ty::NUMBER, Absence::Undefined))
        }
        TyKind::Named(_) => dict_value_ty(ctx, decls, types, stripped),
        TyKind::Object { props, index: idx } => {
            if let Some(idx_ty) = idx {
                return Some(types.with_absences(idx_ty, Absence::Undefined));
            }
            let items: Vec<Ty> = types.object_slice(props).iter().map(|p| p.ty).collect();
            Some(if items.is_empty() {
                Ty::DYNAMIC
            } else {
                types.union(&items)
            })
        }
        TyKind::Generic { .. } if generator(ctx, decls, types, stripped).is_none() => {
            iterated_element(ctx, decls, types, stripped)
                .or_else(|| dict_value_ty(ctx, decls, types, stripped))
        }
        _ => None,
    }
}

pub(crate) fn logical_result(types: &mut TypeTable, op: LogicalOp, left: Ty, right: Ty) -> Ty {
    let (l_in, l_abs) = types.strip_nullish(left);
    let (r_in, r_abs) = types.strip_nullish(right);
    match op {
        LogicalOp::Coalesce => match l_abs {
            None => left,
            Some(_) if l_in == Ty::VOID => right,
            Some(_) => types.join(l_in, right),
        },
        LogicalOp::Or => {
            let j = types.join(l_in, r_in);
            types.with_absences(j, r_abs)
        }
        LogicalOp::And => {
            let j = types.join(left, right);
            types.with_absences(j, Absence::join_optional(l_abs, r_abs))
        }
    }
}
