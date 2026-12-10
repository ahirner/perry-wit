//! Explicit, checked JSON schema conversion into ordinary native aggregates.
use super::*;
use crate::engine::solve::Runtime;
use perry_hir::ir::ObjectPart;
use perry_mir::JsonSchema;

/// Whether every value of `ty` is a number, a string, a boolean or absent. Such a value has no
/// getter, `toJSON` or conversion method. An object of a record, array or date type can gain
/// them through a dynamic alias, which shares its storage.
fn primitive_type(ctx: &Context, ty: TypeHandle) -> bool {
    perry_mir::nested_types(ctx, [ty]).all(|ty| {
        let definition = ty.deref(ctx);
        definition
            .downcast_ref::<pliron::builtin::types::IntegerType>()
            .is_some_and(|integer| integer.width() < 64)
            || definition.is::<perry_mir::OptionalType>()
            || matches!(Kind::of(ctx, ty), Some(Kind::Number | Kind::String))
    })
}

/// Whether `expr` (lowered with MIR type `ty`) is a primitive value or a freshly allocated plain
/// object literal whose every field recursively satisfies the same property (no spreads, computed
/// keys, getters, `toJSON`, or pre-existing objects that could carry own `toJSON` or getters).
fn is_fresh_plain_stringify<'a>(
    ctx: &Context,
    literal_of: &impl Fn(&'a Expr) -> Option<&'a [perry_hir::ir::ClassField]>,
    expr: &'a Expr,
    ty: TypeHandle,
) -> bool {
    if primitive_type(ctx, ty) {
        return true;
    }
    let definition = ty.deref(ctx);
    let Some(record) = definition.downcast_ref::<perry_mir::RecordType>() else {
        return false;
    };
    if record.kind() != perry_mir::RecordKind::Object {
        return false;
    }
    let Ok(record_fields) = record.fields() else {
        return false;
    };
    let Some(mut fields) = crate::hir_compat::object_literal_pairs(expr, literal_of(expr)) else {
        return false;
    };
    fields.all(|(name, value)| {
        name != "toJSON"
            && !matches!(value, Expr::FuncRef(_) | Expr::Closure { .. })
            && record_fields
                .iter()
                .find(|(field_name, _)| field_name == name)
                .is_some_and(|(_, field_ty)| {
                    is_fresh_plain_stringify(ctx, literal_of, value, *field_ty)
                })
    })
}

/// Fails for a value of `ty` that holds a Temporal value, which has no dynamic form: no
/// prototype reaches its methods, and `JSON.stringify` cannot call its `toJSON`.
pub(super) fn dynamic_form(ctx: &Context, ty: TypeHandle) -> Result<()> {
    use crate::methods::Kind;
    let temporal = perry_mir::nested_types(ctx, [ty]).any(|ty| {
        matches!(
            Kind::of(ctx, ty),
            Some(Kind::Instant | Kind::PlainDate | Kind::PlainDateTime)
        )
    });
    ensure_diag!(
        !temporal,
        codes::UNSUPPORTED_CONSTRUCT,
        "a Temporal value as a dynamic value is not supported; convert it with toString()"
    );
    Ok(())
}

/// Accepted deviation: JSON revivers and indentation are diagnosed at compile time.
pub(super) const JSON_CALLBACKS: &str = "JSON revivers and indentation are not supported (accepted profile): parse into a typed shape and transform it in code";

impl<'s> FunctionBuilder<'s, '_> {
    /// `JSON.stringify(value)`.
    pub(super) fn stringify(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let value = self.stringify_operand(ctx, expr)?;
        dynamic_form(ctx, value.get_type(ctx))?;
        let expressions = self.shapes.specialization.instances.expressions();
        if is_fresh_plain_stringify(ctx, &|e| expressions.literal(e), expr, value.get_type(ctx)) {
            return Ok(self.emit_value(JsonStringifyOp::new(ctx, value), ctx));
        }
        self.json_text(ctx, value)
    }

    /// The JSON text of `value`. Once the program has function values, an object can have
    /// getters and `toJSON` methods, so the runtime module serializes it.
    pub(super) fn json_text(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        let text = if primitive_type(ctx, value.get_type(ctx)) {
            None
        } else {
            let undefined = self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![]);
            self.runtime_call(ctx, Runtime::Stringify, &[value, undefined])?
        };
        let Some(text) = text else {
            return Ok(self.emit_value(JsonStringifyOp::new(ctx, value), ctx));
        };
        let ty = perry_mir::SignatureType::OptString.canonical(ctx);
        self.fit(ctx, text, ty)
    }

    /// Whether the code being lowered calls runtime `function`, which its body demands; never in
    /// the runtime module itself, whose operations are the native ones.
    pub(super) fn has_runtime(&self, function: Runtime) -> bool {
        let instances = &self.shapes.specialization.instances;
        let demanded = match self.runtime_demand_override {
            Some(mask) => mask & function.bit() != 0,
            None => instances.demands_runtime(self.frame.owner, function),
        };
        !self.runtime && demanded && instances.runtime.get(function).is_some()
    }

    /// The result of runtime `function` with `arguments` as dynamic values: `None` in the
    /// runtime module itself and where no dynamic value reaches guest code.
    pub(super) fn runtime_call(
        &mut self,
        ctx: &mut Context,
        function: Runtime,
        arguments: &[Value],
    ) -> Result<Option<Value>> {
        if !self.has_runtime(function) {
            return Ok(None);
        }
        self.call_runtime(ctx, function, arguments)
    }

    /// [Self::runtime_call] without the caller's demand: the initializer calls the functions
    /// the solver instantiates for it (`Solver::request_init_runtime`).
    pub(super) fn call_runtime(
        &mut self,
        ctx: &mut Context,
        function: Runtime,
        arguments: &[Value],
    ) -> Result<Option<Value>> {
        let Some(target) = self.shapes.specialization.instances.runtime.get(function) else {
            return Ok(None);
        };
        let signature = self.signatures.solved.callee(target)?;
        let arguments = arguments
            .iter()
            .map(|&argument| self.box_json(ctx, argument))
            .collect::<Result<_>>()?;
        let result = self.emit_signature_call(ctx, signature, arguments, None)?;
        result
            .map(Some)
            .ok_or_else(|| internal!("runtime function {function:?} returns no value"))
    }

    /// Intrinsic `op` of `values`, or the runtime function that runs it where it can call
    /// guest code.
    pub(super) fn guest_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Intrinsic,
        values: Vec<Value>,
    ) -> Result<Value> {
        let function = match (op, values.as_slice()) {
            // `String` and `Number` as function values.
            (Intrinsic::JsonString, &[value]) => {
                return self.display_as(ctx, value, super::coerce::DisplayMode::StringCall);
            }
            (Intrinsic::JsonToNumber | Intrinsic::JsonNumberCall, &[value]) => {
                let primitive = self.primitive_operand(ctx, value, "number")?;
                return Ok(self.intrinsic(ctx, op, vec![primitive]));
            }
            // ToPropertyKey of an object key calls its methods.
            (Intrinsic::JsonDescriptor, &[target, key]) => {
                let key = self.property_key(ctx, key)?;
                return Ok(self.intrinsic(ctx, op, vec![target, key]));
            }
            (Intrinsic::JsonDefineProperty, _) => Runtime::DefineProperty,
            (Intrinsic::JsonDefineProperties, _) => Runtime::DefineProperties,
            (Intrinsic::JsonCreateWith, _) => Runtime::Create,
            (Intrinsic::JsonArrayJoin, _) => Runtime::Join,
            (Intrinsic::JsonErrorToString, _) => Runtime::ErrorToString,
            (Intrinsic::JsonBytesNew, _) => Runtime::Bytes,
            _ => return Ok(self.intrinsic(ctx, op, values)),
        };
        if values
            .iter()
            .all(|value| primitive_type(ctx, value.get_type(ctx)))
        {
            return Ok(self.intrinsic(ctx, op, values));
        }
        match self.runtime_call(ctx, function, &values)? {
            Some(value) => Ok(value),
            None => Ok(self.intrinsic(ctx, op, values)),
        }
    }

    /// The intrinsic `op` that `runtime.ts` calls as an ambient function with `args`, run as
    /// the built-in call it implements: each JSON operand boxed, each other one fitted to its
    /// type.
    pub(super) fn bridged_intrinsic(
        &mut self,
        ctx: &mut Context,
        op: Intrinsic,
        args: &'s [Expr],
    ) -> Result<Option<Value>> {
        if args.len() != op.arity() {
            bail_internal!("{op:?} takes {} operands", op.arity());
        }
        let mut values = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            let value = if op.takes_json(index) {
                self.dynamic_operand(ctx, arg)?
            } else {
                let ty = (op.operand_type(ctx, index))
                    .ok_or_else(|| internal!("{op:?} takes no value as operand {index}"))?;
                let value = self.expression_with(ctx, arg, Some(ty))?;
                self.fit(ctx, value, ty)?
            };
            values.push(value);
        }
        if op.result_kinds().is_empty() {
            self.intrinsic_void(ctx, op, values);
            return Ok(None);
        }
        self.guest_intrinsic(ctx, op, values).map(Some)
    }

    pub(super) fn stringify_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        let mut value = self.expression(ctx, expr)?;
        if let Some(src) = self.integer64_source(ctx, value) {
            value = src;
        } else if let Expr::LocalGet(id) = expr
            && let Some(int_ty) = self.locals.get(*id).and_then(|local| local.writes.integer)
            && int_ty.deref(ctx).width() == 64
        {
            let int_handle: TypeHandle = int_ty.into();
            value = self.emit_value(NumericCastOp::new(ctx, value, int_handle), ctx);
        }
        Ok(value)
    }

    /// `JSON.stringify(value, replacer)`, which the runtime module serializes.
    pub(super) fn stringify_replaced(
        &mut self,
        ctx: &mut Context,
        expr: &'s Expr,
        replacer: &'s Expr,
    ) -> Result<Value> {
        if matches!(replacer, Expr::Null | Expr::Undefined) {
            return self.stringify(ctx, expr);
        }
        let value = self.stringify_operand(ctx, expr)?;
        let replacer = self.dynamic_operand(ctx, replacer)?;
        let text = self
            .runtime_call(ctx, Runtime::Stringify, &[value, replacer])?
            .ok_or_else(|| internal!("a JSON.stringify replacer needs the runtime module"))?;
        let ty = perry_mir::SignatureType::OptString.canonical(ctx);
        self.fit(ctx, text, ty)
    }

    pub(super) fn decode_json(
        &mut self,
        ctx: &mut Context,
        input: Value,
        target: TypeHandle,
    ) -> Result<Value> {
        ensure_unsupported!(
            JsonSchema::supports_descriptor(ctx, target),
            "unsupported JSON schema"
        );
        Ok(self.emit_value(perry_mir::JsonDecodeOp::new(ctx, input, target), ctx))
    }

    /// Unsupported cursor targets retain the JSON value for later coercion.
    pub(super) fn parse_json_text(
        &mut self,
        ctx: &mut Context,
        text: Value,
        expected: Option<TypeHandle>,
    ) -> Result<Value> {
        match expected
            .filter(|ty| !ty.deref(ctx).is::<JsonType>() && JsonSchema::supports_cursor(ctx, *ty))
        {
            Some(target) => self.decode_json(ctx, text, target),
            None => Ok(self.intrinsic(ctx, Intrinsic::JsonParse, vec![text])),
        }
    }

    pub(super) fn object_spread(
        &mut self,
        ctx: &mut Context,
        parts: &'s [ObjectPart],
        expected: Option<TypeHandle>,
        solved: Option<crate::engine::types::Ty>,
    ) -> Result<Value> {
        use crate::engine::types::{Ty, TyKind};
        let record = |ty| {
            perry_mir::typed::<RecordType>(ctx, present_type(ctx, ty))
                .filter(|r| r.deref(ctx).kind() == RecordKind::Object)
        };
        if let Some(ty) = expected
            && self.shapes.collection(ctx, ty).is_some()
        {
            bail_diag!(
                codes::TYPE_MISMATCH,
                "a plain object cannot initialize a Map or Set"
            );
        }
        if let Some(fields) = hir_compat::literal_properties(parts) {
            return self.record_literal(ctx, &fields, expected, RecordKind::Object);
        }
        let target = if solved == Some(Ty::DYNAMIC) {
            None
        } else {
            match expected.and_then(record) {
                Some(record) => Some(record),
                None => solved
                    .filter(|&ty| {
                        matches!(self.shapes.types.source.kind(ty), TyKind::Object { .. })
                    })
                    .filter(|&ty| !self.shapes.types.source.is_open(ty))
                    .map(|ty| self.shapes.resolved_binding(ty))
                    .transpose()?
                    .and_then(|b| record(b.carrier)),
            }
        };
        let object = self.intrinsic(ctx, Intrinsic::JsonObject, vec![]);
        let json = object.get_type(ctx);
        for part in parts {
            match part {
                ObjectPart::Computed { key, value } => {
                    let key = self.dynamic_operand(ctx, key)?;
                    let key = self.property_key(ctx, key)?;
                    let val = self.dynamic_operand(ctx, value)?;
                    if self.shapes.specialization.flags.reads_function_name
                        && matches!(value, Expr::Closure { .. })
                    {
                        let zero = self.i32(ctx, 0);
                        self.intrinsic_void(
                            ctx,
                            Intrinsic::JsonSetFunctionName,
                            vec![val, key, zero],
                        );
                    }
                    self.define_member(ctx, object, key, val, None, ENUMERABLE);
                }
                ObjectPart::Define(name, expr) => {
                    let key = self.string(ctx, name);
                    let hint = target
                        .and_then(|r| r.deref(ctx).field(name))
                        .map_or(json, |(_, ty)| ty);
                    let value = self.expression_with(ctx, expr, Some(hint))?;
                    self.intrinsic_void(ctx, Intrinsic::JsonSet, vec![object, key, value]);
                }
                ObjectPart::Spread(expr) => {
                    let input = self.expression_with(ctx, expr, Some(json))?;
                    self.copy_properties(ctx, object, input, &[])?;
                }
            }
        }
        match target {
            Some(target) => self.decode_json(ctx, object, target.into()),
            None => Ok(object),
        }
    }

    pub(super) fn copy_properties(
        &mut self,
        ctx: &mut Context,
        object: Value,
        source: Value,
        excluded: &[String],
    ) -> Result<()> {
        use crate::lower::control_flow::{Holes, Input};
        if excluded.is_empty() && self.shapes.specialization.instances.dispatcher.is_none() {
            self.intrinsic_void(ctx, Intrinsic::JsonSpreadProperties, vec![object, source]);
            return Ok(());
        }
        let keys = self.intrinsic(ctx, Intrinsic::JsonEnumerableKeys, vec![source]);
        self.iterate(
            ctx,
            Input::Array(keys, Holes::Dense),
            |b, ctx, key, _, next, _| {
                let key = key.into_value(b, ctx)?;
                for name in excluded {
                    let name = b.string(ctx, name);
                    let equal = b.intrinsic(ctx, Intrinsic::JsonStrictEqual, vec![name, key]);
                    let copy = b.new_block(ctx, "copy_property");
                    b.branch(ctx, equal, next, copy);
                    b.switch_to(copy);
                }
                let value = b.dynamic_property(ctx, source, key, None)?;
                b.define_member(ctx, object, key, value, None, ENUMERABLE);
                Ok(())
            },
        )
    }

    pub(super) fn json_operand(&mut self, ctx: &mut Context, value: Value) -> Option<Value> {
        let ty = value.get_type(ctx);
        let json = present_type(ctx, ty).deref(ctx).is::<JsonType>();
        let boxed = !ty.deref(ctx).is::<JsonType>();
        // An optional JSON value, which no Temporal value is, boxes with its absence.
        json.then(|| match boxed {
            true => self.emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx),
            false => value,
        })
    }

    pub(super) fn dynamic_operand(&mut self, ctx: &mut Context, expr: &'s Expr) -> Result<Value> {
        match expr {
            Expr::Null => Ok(self.intrinsic(ctx, Intrinsic::JsonNull, vec![])),
            Expr::Undefined => Ok(self.intrinsic(ctx, Intrinsic::JsonUndefined, vec![])),
            _ => {
                let value = self.expression(ctx, expr)?;
                Ok(self.box_json(ctx, value)?)
            }
        }
    }

    pub(super) fn box_json(&mut self, ctx: &mut Context, value: Value) -> Result<Value> {
        if value.get_type(ctx).deref(ctx).is::<JsonType>() {
            return Ok(value);
        }
        dynamic_form(ctx, value.get_type(ctx))?;
        Ok(self.emit_value(perry_mir::JsonBoxOp::new(ctx, value), ctx))
    }
}
