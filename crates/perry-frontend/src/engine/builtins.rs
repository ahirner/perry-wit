//! Built-in expression, method, property, and constructor typing over dense `Ty`.
use super::types::{Ty, TyKind, TypeTable};
use crate::engine::types::WitView;
use crate::{
    Absence,
    collections::{CollectionViewKind, IteratorMethod},
    methods::{Kind, Method, MethodResult, Receiver},
    shapes::{self, Declarations},
    source::CollectionKind,
};
use perry_hir::ir::{BinaryOp, Expr, LogicalOp, UnaryOp};
use pliron::context::Context;

pub(crate) const SETTLED: &str = "PromiseSettledResult";

fn dense_array(types: &TypeTable, ty: Ty) -> bool {
    matches!(types.kind(ty), TyKind::Array(_))
        || matches!(types.kind(ty), TyKind::Cell { kind, .. } if kind.is_array())
}

pub(crate) fn receiver_of(
    ctx: &Context,
    decls: &Declarations,
    types: &TypeTable,
    ty: Ty,
) -> Option<Receiver> {
    match types.kind(types.widened(ty)) {
        _ if dense_array(types, ty) => Some(Receiver::Value(Kind::Array)),
        TyKind::Union(span)
            if !types.ty_slice(span).is_empty()
                && types.ty_slice(span).iter().all(|&m| dense_array(types, m)) =>
        {
            Some(Receiver::Value(Kind::Array))
        }
        TyKind::Regex(_) => Some(Receiver::Value(Kind::Regex)),
        TyKind::String => Some(Receiver::Value(Kind::String)),
        TyKind::Number | TyKind::Int32 => Some(Receiver::Value(Kind::Number)),
        TyKind::Integer(domain) => Some(Receiver::Value(if domain.deref(ctx).width() == 64 {
            Kind::BigInt
        } else {
            Kind::Number
        })),
        TyKind::Boolean => Some(Receiver::Value(Kind::Boolean)),
        TyKind::BigInt => Some(Receiver::Value(Kind::BigInt)),
        TyKind::Named(id) | TyKind::Generic { base: id, .. }
            if decls.declaration(id).is_none()
                && decls.symbol(id).is_none_or(|s| s.foreign.is_none()) =>
        {
            let name = id.get(ctx);
            if IteratorMethod::from_array_name(name).is_some() {
                return Some(Receiver::Iterator);
            }
            if name == "WeakMap" {
                return Some(Receiver::Weak(CollectionKind::Map));
            }
            if name == "WeakSet" {
                return Some(Receiver::Weak(CollectionKind::Set));
            }
            CollectionKind::from_type_name(name)
                .map(Receiver::Collection)
                .or_else(|| CollectionViewKind::from_type_name(name).map(|_| Receiver::Iterator))
                .or_else(|| Kind::builtin(name).map(Receiver::Value))
        }
        _ => None,
    }
}

pub(crate) fn iterated_element(ctx: &Context, types: &mut TypeTable, ty: Ty) -> Option<Ty> {
    let (ty, _) = types.strip_nullish(ty);
    match types.kind(ty) {
        TyKind::Dynamic => Some(Ty::DYNAMIC),
        TyKind::String => Some(Ty::STRING),
        TyKind::Array(elem) => Some(elem),
        TyKind::Tuple(span) => Some(types.union_span(span)),
        TyKind::Union(span) => {
            let mut elems = Vec::new();
            for m in types.ty_slice(span).to_vec() {
                elems.push(iterated_element(ctx, types, m)?);
            }
            (!elems.is_empty()).then(|| types.union(&elems))
        }
        TyKind::Literal(_) => Some(Ty::STRING),
        TyKind::Named(id) if id.get(ctx) == "Uint8Array" => Some(Ty::NUMBER),
        TyKind::Generic { base, args } => {
            let name = base.get(ctx);
            let arguments = types.ty_slice(args);
            if matches!(name.as_str(), "Array" | "ReadonlyArray") {
                return match arguments {
                    &[element] => Some(element),
                    _ => None,
                };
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

#[derive(Clone, Copy)]
pub(crate) struct MethodResultArgs<'a> {
    pub(crate) receiver: Ty,
    pub(crate) arg0: Option<Ty>,
    pub(crate) arg0_expr: Option<&'a Expr>,
    pub(crate) callback_result: Option<Ty>,
    pub(crate) sparse_arrays: bool,
}
impl<'a> MethodResultArgs<'a> {
    pub(super) fn call(receiver: Ty, args: &'a [Expr], types: &[Ty], sparse_arrays: bool) -> Self {
        Self {
            arg0: types.first().copied(),
            arg0_expr: args.first(),
            sparse_arrays,
            ..Self::receiver_only(receiver)
        }
    }

    pub(crate) fn receiver_only(receiver: Ty) -> Self {
        Self {
            receiver,
            arg0: None,
            arg0_expr: None,
            callback_result: None,
            sparse_arrays: false,
        }
    }
}

pub(crate) fn apply_method_result(
    ctx: &Context,
    types: &mut TypeTable,
    rule: MethodResult,
    call: MethodResultArgs<'_>,
) -> Ty {
    let MethodResultArgs {
        receiver,
        arg0,
        arg0_expr,
        callback_result,
        sparse_arrays,
    } = call;
    match rule {
        MethodResult::Mapped => match callback_result {
            Some(Ty::BOTTOM) => Ty::BOTTOM,
            Some(ret) if !types.is_open(ret) => {
                let elem = if sparse_arrays {
                    types.with_absences(ret, Absence::Undefined)
                } else {
                    ret
                };
                types.array(elem)
            }
            _ => Ty::OPEN,
        },
        MethodResult::FlatMapped => match callback_result {
            Some(Ty::BOTTOM) => Ty::BOTTOM,
            Some(ret) if !types.is_open(ret) => {
                if matches!(types.kind(ret), TyKind::Array(_)) {
                    ret
                } else {
                    types.array(ret)
                }
            }
            _ => Ty::OPEN,
        },
        MethodResult::Receiver => receiver,
        MethodResult::Flat => {
            let zero = matches!(arg0_expr, Some(Expr::Number(n)) if *n <= 0.0)
                || matches!(arg0_expr, Some(Expr::Integer(n)) if *n <= 0);
            let (stripped, _) = types.strip_nullish(receiver);
            match types.kind(stripped) {
                TyKind::Array(inner) if !zero => {
                    let (def, states) = types.strip_nullish(inner);
                    let elem = match types.kind(def) {
                        TyKind::Array(e) => e,
                        _ => def,
                    };
                    let with_states = types.with_absences(elem, states);
                    types.array(with_states)
                }
                _ => stripped,
            }
        }
        MethodResult::Element | MethodResult::At => {
            let (stripped, _) = types.strip_nullish(receiver);
            if rule == MethodResult::At && stripped == Ty::STRING {
                return types.with_absences(Ty::STRING, Absence::Undefined);
            }
            iterated_element(ctx, types, stripped)
                .map_or(Ty::OPEN, |e| types.with_absences(e, Absence::Undefined))
        }
        MethodResult::Reduced => {
            if callback_result == Some(Ty::BOTTOM) {
                return Ty::BOTTOM;
            }
            if let Some(ret) = callback_result
                && !types.is_open(ret)
                && ret != Ty::VOID
            {
                return ret;
            }
            if let Some(init) = arg0
                && !types.is_open(init)
            {
                return init;
            }
            let stripped = types.strip_nullish(receiver).0;
            match types.kind(stripped) {
                TyKind::Array(elem) => elem,
                _ => Ty::OPEN,
            }
        }
        MethodResult::Signature(kinds) => signature_result(ctx, types, kinds),
        MethodResult::StreamReader => {
            let byob = arg0_expr.is_some_and(|arg| match arg {
                Expr::Object(p) => p
                    .iter()
                    .any(|(k, v)| k == "mode" && matches!(v, Expr::String(s) if s == "byob")),
                Expr::New { args, .. } => args
                    .iter()
                    .any(|v| matches!(v, Expr::String(s) if s == "byob")),
                _ => false,
            });
            native_ty(
                ctx,
                types,
                if byob { Kind::ByobReader } else { Kind::Reader },
            )
        }
        MethodResult::IteratorNext => {
            let item = iterated_element(ctx, types, receiver).unwrap_or(Ty::OPEN);
            let item = types.with_absences(item, Absence::Undefined);
            let done = types.property("done", Ty::BOOLEAN, false);
            let value = types.property("value", item, false);
            types.object(&[done, value], None)
        }
        MethodResult::Iterator(method) => {
            iterator_view(ctx, types, receiver, method).unwrap_or(Ty::OPEN)
        }
        MethodResult::Lookup => {
            let (stripped, _) = types.strip_nullish(receiver);
            if let TyKind::Generic { base, args } = types.kind(stripped)
                && matches!(base.get(ctx).as_str(), "Map" | "ReadonlyMap")
                && let [_, val] = types.ty_slice(args)
            {
                let v = *val;
                types.with_absences(v, Absence::Undefined)
            } else {
                Ty::OPEN
            }
        }
        MethodResult::Duration => {
            let props = [
                ("blank", Ty::BOOLEAN),
                ("days", Ty::NUMBER),
                ("months", Ty::NUMBER),
                ("sign", Ty::NUMBER),
                ("weeks", Ty::NUMBER),
                ("years", Ty::NUMBER),
            ]
            .map(|(name, ty)| types.property(name, ty, false));
            types.object(&props, None)
        }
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

pub(crate) fn binary_result(types: &mut TypeTable, op: BinaryOp, left: Ty, right: Ty) -> Ty {
    let is_str = |t: Ty| {
        matches!(types.kind(t), TyKind::String) || matches!(types.kind(t), TyKind::Literal(_))
    };
    let is_mixed_str = |t: Ty| {
        matches!(types.kind(t), TyKind::Union(span) if types.ty_slice(span).iter().any(|&m| {
            !matches!(m, Ty::NUMBER | Ty::INT32 | Ty::BOOLEAN | Ty::NULL | Ty::VOID)
                && (is_str(m) || !matches!(types.kind(m), TyKind::Bottom | TyKind::Open))
        }))
    };
    if [left, right].contains(&Ty::DYNAMIC)
        && matches!(
            op,
            BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Mod
                | BinaryOp::Pow
        )
    {
        return if op == BinaryOp::Add && (is_str(left) || is_str(right)) {
            Ty::STRING
        } else {
            Ty::DYNAMIC
        };
    }
    if op == BinaryOp::Add {
        if is_str(left) || is_str(right) {
            return Ty::STRING;
        }
        if left == Ty::BOTTOM || right == Ty::BOTTOM {
            return Ty::BOTTOM;
        }
        if left == Ty::BIGINT && right == Ty::BIGINT {
            return Ty::BIGINT;
        }
        if is_mixed_str(left) || is_mixed_str(right) {
            return types.union(&[Ty::NUMBER, Ty::STRING]);
        }
        return Ty::NUMBER;
    }
    if left == Ty::BIGINT && right == Ty::BIGINT {
        Ty::BIGINT
    } else {
        Ty::NUMBER
    }
}

pub(crate) fn unary_result(op: UnaryOp, operand: Ty) -> Ty {
    match op {
        UnaryOp::Not => Ty::BOOLEAN,
        UnaryOp::Neg | UnaryOp::Pos | UnaryOp::BitNot => {
            if operand == Ty::BIGINT {
                Ty::BIGINT
            } else {
                Ty::NUMBER
            }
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
    let decoder = |expr| Required(expr, Kind::Decoder, "a TextDecoder");
    let (op, inputs) = recipes! {
        Expr::NativeMethodCall { module, method, args, .. }
            if module == "util/types" && method == "isArrayBufferView" && args.len() == 1
            => JsonIsView(Dynamic(args.first()));
        Expr::NativeMethodCall { module, method, args, .. }
            if module == "util/types" && method == "isUint8Array" && args.len() == 1
            => JsonIsBytes(Dynamic(args.first()));
        Expr::New { class_name, args, .. } if builtin && matches!(class_name.as_str(), "WeakMap" | "WeakSet") && args.is_empty()
            => WeakNew();
        Expr::New { class_name, args, .. } if builtin && class_name == "ArrayBuffer"
            => BufferNew(Length(args.first()));
        Expr::New { class_name, args, .. } if builtin && class_name == "Uint8Array"
            => JsonBytesNew(Dynamic(args.first()), Dynamic(args.get(1)), Dynamic(args.get(2)));
        Expr::New { class_name, args, .. } if builtin && class_name == "SuppressedError"
            => SuppressedNew(Dynamic(args.first()), Dynamic(args.get(1)), ErrorMessage(args.get(2)));
        Expr::Uint8ArrayNew(None) => BytesNew(Length(None));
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
        Expr::StringFromCodePoint(v) => StringFromCodePoint(Number(v));
        Expr::DateParse(v) => DateParse(string(v));
        Expr::Atob(v) => Atob(Display(v));
        Expr::Btoa(v) => Btoa(Display(v));
        Expr::ParseFloat(v) => ParseFloat(Display(v));
        Expr::EncodeURIComponent(v) => EncodeUriComponent(string(v));
        Expr::EnvGet(name) => EnvGet(Literal(name));
        Expr::UrlSearchParamsNew(v) => ParamsNew(optional_string(v.as_deref()));
        Expr::UrlGetSearchParams(v) => UrlSearchParams(Required(v, Kind::Url, "a URL"));
        Expr::TextDecoderFatal(v) => DecoderFatal(decoder(v));
        Expr::TextDecoderIgnoreBom(v) => DecoderIgnoreBom(decoder(v));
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
        [SignatureType::Incoming] => types.named(ctx, "__PerryIncoming"),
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
        Expr::JsonParse(_) | Expr::JsonParseWithReviver(..) => Ty::DYNAMIC,
        Expr::SymbolNew(_) | Expr::SymbolFor(_) | Expr::WellKnownSymbol(_) => Ty::SYMBOL,
        Expr::ObjectGetOwnPropertySymbols(_) => types.array(Ty::SYMBOL),
        // Each evaluation of a class definition creates its class object, which a test for the
        // class's shared first evaluation therefore never finds.
        Expr::ClassIsFirstEvaluation { .. } => types.boolean_literal(false),
        expr if let Some((op, _)) = hir_intrinsic(expr, false) => {
            signature_result(ctx, types, op.result_kinds())
        }
        Expr::Uint8ArraySet { .. } => Ty::NUMBER,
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
        TyKind::String | TyKind::Literal(_) if property == "length" => Some(Ty::NUMBER),
        kind if property == "length"
            && (dense_array(types, stripped) || matches!(kind, TyKind::Tuple(_))) =>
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
            // A property the runtime reads as a dynamic value, such as an error's `stack`, holds
            // whatever was stored, whatever its declaration says.
            if let Some(receiver) = receiver_of(ctx, decls, types, stripped)
                && let Some(method) = Method::lookup(receiver, property).filter(|m| m.is_property())
                && apply_method_result(
                    ctx,
                    types,
                    method.result_rule(),
                    MethodResultArgs::receiver_only(stripped),
                ) == Ty::DYNAMIC
            {
                return Some(Ty::DYNAMIC);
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
                    return Some(if domain.deref(ctx).width() == 64 {
                        Ty::BIGINT
                    } else {
                        Ty::NUMBER
                    });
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
        let receiver = match types.kind(stripped) {
            TyKind::Tuple(_) => Receiver::Value(Kind::Array),
            _ => receiver_of(ctx, decls, types, stripped)?,
        };
        if receiver == Receiver::Value(Kind::Url) {
            if property == "searchParams" {
                return Some(native_ty(ctx, types, Kind::SearchParams));
            }
            if crate::methods::URL_STRING_FIELDS.contains(&property) {
                return Some(Ty::STRING);
            }
        }
        Method::lookup(receiver, property)
            .filter(|m| m.is_property())
            .map(|m| {
                apply_method_result(
                    ctx,
                    types,
                    m.result_rule(),
                    MethodResultArgs::receiver_only(stripped),
                )
            })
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
    match types.kind(stripped) {
        TyKind::Dynamic | TyKind::Func(_) => Some(Ty::DYNAMIC),
        TyKind::Array(elem) => Some(elem),
        TyKind::String => Some(Ty::STRING),
        TyKind::Tuple(span) => match position {
            Some(i) => Some(types.ty_slice(span).get(i).copied().unwrap_or(Ty::VOID)),
            None => Some(types.union_span(span)),
        },
        TyKind::Named(id) if id.get(ctx) == "Uint8Array" => {
            Some(types.with_absences(Ty::NUMBER, Absence::Undefined))
        }
        TyKind::Named(id) => dict_value_ty(ctx, decls, types, stripped).or_else(|| {
            let ty = types.wit_type(ctx, decls.foreign_type(ctx, id)?, WitView::Definition);
            match types.kind(ty) {
                TyKind::Array(elem) => Some(elem),
                _ => None,
            }
        }),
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
        TyKind::Generic { .. } => iterated_element(ctx, types, stripped)
            .or_else(|| dict_value_ty(ctx, decls, types, stripped)),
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
