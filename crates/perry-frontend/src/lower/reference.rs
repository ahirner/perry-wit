//! An evaluated property reference retains its key through GetValue and PutValue.
use super::*;
use crate::engine::decisions::{MemberCall, SiteResolution};
use crate::engine::types::InstanceId;
use crate::lower::shapes::dict_entry_types;
use hir_compat::{Access, MemberKey};
use perry_mir::{PrivateAccess, iteration::IterableRecord};
use std::borrow::Cow;

#[derive(Clone, Copy)]
pub(super) enum Visibility<'a> {
    Public,
    Hidden,
    Private(hir_compat::PrivateName<'a>),
}

pub(super) enum Member<'a> {
    Field(Cow<'a, str>, Visibility<'a>, TypeHandle),
    Dictionary(Value, TypeHandle),
    Element(Value, TypeHandle),
    Typed(Value, &'static perry_mir::TypedArrayOps),
    Length,
    LastIndex,
    Accessors { call: MemberCall, strict: bool },
    Dynamic(Value),
    Private(Value, hir_compat::PrivateName<'a>),
}

impl<'a> Member<'a> {
    pub(super) fn definition(field: &'a perry_hir::ir::ClassField, ty: TypeHandle) -> Self {
        let visibility = if hir_compat::hidden_field(field) {
            Visibility::Hidden
        } else {
            Visibility::Public
        };
        Self::Field(field.name.as_str().into(), visibility, ty)
    }
}

impl<'s> FunctionBuilder<'s, '_> {
    fn assigned_value(
        &mut self,
        member: &Member<'_>,
        ctx: &mut Context,
        expr: &'s Expr,
    ) -> Result<Value> {
        match *member {
            Member::Field(_, _, ty) | Member::Dictionary(_, ty) | Member::Element(_, ty) => {
                self.expression_with(ctx, expr, Some(ty))
            }
            _ => self.expression(ctx, expr),
        }
    }

    fn check_member(
        &mut self,
        member: &Member<'_>,
        ctx: &mut Context,
        object: Value,
        access: PrivateAccess,
    ) -> Result<()> {
        match *member {
            Member::Private(key, name) => {
                self.private_member(ctx, object, key, name, access);
            }
            Member::Field(ref field, Visibility::Private(name), _) => {
                let test = FieldPresentOp::new(ctx, object, field.to_string()).to_diag(ctx)?;
                let held = self.mir.emit_value(test, ctx);
                self.require_private(ctx, held, name, access);
            }
            _ => {}
        }
        Ok(())
    }

    fn read_reference(
        &mut self,
        member: &Member<'_>,
        ctx: &mut Context,
        object: Value,
    ) -> Result<Value> {
        self.check_member(member, ctx, object, PrivateAccess::Read)?;
        Ok(match *member {
            Member::Field(ref name, _, ty) => {
                let op = FieldGetOp::with_type(ctx, object, name.to_string(), ty).to_diag(ctx)?;
                self.field_read(ctx, op)?
            }
            Member::Accessors { call, .. } => match call.getter() {
                Some(get) => self.read_accessor(ctx, object, get)?,
                None => self.absent_literal(ctx, Absent::Undefined, None)?,
            },
            Member::Dictionary(key, v) => self.kv_get(ctx, object, key, v)?,
            Member::Element(index, _) => {
                let op = ArrayGetOp::new(ctx, object, index).to_diag(ctx)?;
                self.mir.emit_value(op, ctx)
            }
            Member::Typed(index, ops) => self.intrinsic(ctx, ops.get, vec![object, index]),
            Member::Length => self.mir.array_length(ctx, object),
            Member::LastIndex => self.intrinsic(ctx, Intrinsic::RegexLastIndex, vec![object]),
            Member::Private(key, _) | Member::Dynamic(key) => {
                self.dynamic_property(ctx, object, key, None)?
            }
        })
    }

    pub(super) fn write_reference(
        &mut self,
        member: Member<'_>,
        ctx: &mut Context,
        object: Value,
        value: Value,
    ) -> Result<Value> {
        self.check_member(&member, ctx, object, PrivateAccess::Write)?;
        match member {
            Member::Field(name, visibility, ty) => {
                let value = self.fit(ctx, value, ty)?;
                let set = if !matches!(visibility, Visibility::Public) {
                    FieldSetOp::private
                } else {
                    FieldSetOp::new
                };
                self.mir
                    .emit(set(ctx, object, name.into_owned(), value), ctx);
                return Ok(self.bigint_view(ctx, value));
            }
            Member::Accessors { call, strict } => {
                if let Some(set) = call.setter() {
                    self.call_values(
                        ctx,
                        self.definitions.solved.instance(set)?,
                        [object, value].into_iter(),
                    )?;
                } else if strict {
                    self.raise_error(
                        ctx,
                        ErrorKind::TypeError,
                        "Cannot set a property with only a getter",
                    );
                }
            }
            Member::Dictionary(key, _) => {
                self.kv_set(ctx, object, key, value)?;
            }
            Member::Element(index, ty) => {
                let stored = self.fit(ctx, value, ty)?;
                self.mir
                    .emit(ArraySetOp::new(ctx, object, index, stored), ctx);
            }
            Member::Typed(index, ops) => {
                let primitive = self.primitive_operand(ctx, value, "number")?;
                let stored = if ops.bigint() {
                    if primitive
                        .get_type(ctx)
                        .deref(ctx)
                        .is::<perry_mir::BigIntType>()
                    {
                        primitive
                    } else {
                        let json = self.box_json(ctx, primitive)?;
                        self.intrinsic(ctx, Intrinsic::JsonToElementBigInt, vec![json])
                    }
                } else {
                    self.convert_number(ctx, primitive, Intrinsic::JsonToNumber)?
                };
                self.intrinsic_void(ctx, ops.set, vec![object, index, stored]);
            }
            Member::Length => self.set_array_length(ctx, object, value)?,
            Member::LastIndex => {
                let stored = self.require_number(ctx, value)?;
                self.intrinsic_void(ctx, VoidIntrinsic::RegexSetLastIndex, vec![object, stored])
            }
            Member::Private(key, _) | Member::Dynamic(key) => {
                self.dynamic_property(ctx, object, key, Some(value))?;
            }
        }
        Ok(value)
    }

    fn member_slot(
        &mut self,
        ctx: &mut Context,
        site: &'s Expr,
        ty: TypeHandle,
        key: MemberKey<'s>,
    ) -> Result<Member<'s>> {
        let Some(kind) = Kind::of(ctx, ty) else {
            bail_unsupported!("unsupported value type")
        };
        let private = hir_compat::Reference::of(site)
            .and_then(|r| hir_compat::PrivateName::of(r.object))
            .map(|(name, _)| name);
        if kind == Kind::Json {
            if let Some(name) = private {
                let key = self.private_symbol(ctx, name)?;
                return Ok(Member::Private(key, name));
            }
            return Ok(Member::Dynamic(self.member_key(ctx, key)?));
        }
        if let Some((_, v, _)) = dict_entry_types(ctx, ty) {
            let key = match key {
                MemberKey::Named(name, _) => self.mir.string(ctx, name),
                MemberKey::Computed(expr, _) => self.expression(ctx, expr)?,
            };
            return Ok(Member::Dictionary(key, v));
        }
        let field_slot = |ctx: &Context, record: TypedHandle<RecordType>, name: Cow<'s, str>| {
            let (index, ty) = record.deref(ctx).field(&name).ok_or_else(|| {
                diag!(
                    codes::TYPE_MISMATCH,
                    "property {name} does not exist on this shape (subset rule R1)"
                )
            })?;
            Ok(if let Some(private) = private {
                Member::Field(name, Visibility::Private(private), ty)
            } else if let Some((field, _)) = self
                .shapes
                .class_records
                .get(&record.into())
                .and_then(|class| class.fields.get(index))
            {
                Member::definition(field, ty)
            } else {
                Member::Field(name, Visibility::Public, ty)
            })
        };
        let builtin = match key {
            MemberKey::Computed(index, _) => {
                if let Some(array) = perry_mir::typed::<ArrayType>(ctx, ty) {
                    let element = array.deref(ctx).element();
                    return Ok(Member::Element(self.index(ctx, index)?, element));
                }
                if let Some(ops) = perry_mir::TypedArrayOps::of(kind) {
                    return Ok(Member::Typed(self.index(ctx, index)?, ops));
                }
                if let Some(record) = perry_mir::typed::<RecordType>(ctx, ty) {
                    if let Some(position) =
                        self.definitions.plan.instances.locals.tuple_position(index)
                    {
                        let name = if record.deref(ctx).kind() == RecordKind::Tuple {
                            format!("_{position}")
                        } else {
                            position.to_string()
                        };
                        return field_slot(ctx, record, name.into());
                    }
                    return Ok(Member::Dynamic(self.dynamic_operand(ctx, index)?));
                }
                kind.label()
            }
            MemberKey::Named(field, _) => {
                if kind == Kind::Array && field == "length" {
                    return Ok(Member::Length);
                }
                if kind == Kind::Regex && field == "lastIndex" {
                    return Ok(Member::LastIndex);
                }
                match perry_mir::typed::<RecordType>(ctx, ty) {
                    Some(shape) => match shape.deref(ctx).kind() {
                        RecordKind::Object => return field_slot(ctx, shape, field.into()),
                        RecordKind::Callable => "function",
                        RecordKind::Iterable(IterableRecord::Collection(kind)) => kind.name(),
                        RecordKind::Tuple
                        | RecordKind::Sequence(_)
                        | RecordKind::DictionaryEntry => "tuple",
                        RecordKind::Iterable(IterableRecord::Iterator(_)) => "iterator",
                    },
                    None => kind.label(),
                }
            }
        };
        bail_unsupported!("own properties of a statically typed {builtin} are not supported")
    }

    pub(super) fn read_accessor(
        &mut self,
        ctx: &mut Context,
        object: Value,
        target: InstanceId,
    ) -> Result<Value> {
        match self.call_values(
            ctx,
            self.definitions.solved.instance(target)?,
            std::iter::once(object),
        )? {
            Some(value) => Ok(value),
            None => self.absent_literal(ctx, Absent::Undefined, None),
        }
    }

    pub(super) fn reference(
        &mut self,
        ctx: &mut Context,
        site: &'s Expr,
        reference: hir_compat::Reference<'s>,
        resolution: Option<SiteResolution>,
    ) -> Result<Option<Value>> {
        let hir_compat::Reference {
            object,
            key,
            access,
        } = reference;
        let dynamic = matches!(resolution, Some(SiteResolution::DynamicMember));
        let locals = &self.definitions.plan.instances.locals;
        if let Some((id, expr)) = locals.checked_class_write(reference) {
            let ty = self.local_binding(ctx, id)?.writes.carrier;
            let ty = if dynamic {
                JsonType::get(ctx).into()
            } else {
                present_type(ctx, ty)
            };
            let slot = self.member_slot(ctx, site, ty, key)?;
            let value = self.assigned_value(&slot, ctx, expr)?;
            let object = self.defined_operand(ctx, object)?;
            return self.write_reference(slot, ctx, object, value).map(Some);
        }
        let receiver = if matches!(object, Expr::ClassRef(_))
            && let Some(field) = self.static_field(object)
        {
            match field {
                StaticField::Class(class, _) => self.class_object(ctx, class)?,
                StaticField::Local(id) => {
                    return match access {
                        Access::Read => self.load_local(ctx, id),
                        Access::Assign(value) => return self.assign_binding(ctx, id, value),
                        Access::Update { op, prefix, .. } => self.update(ctx, id, op, prefix),
                        Access::Delete => {
                            let receiver = self.expression(ctx, object)?;
                            self.delete_operator(ctx, receiver, key)
                        }
                    }
                    .map(Some);
                }
            }
        } else {
            self.expression(ctx, object)
                .map_err(|e| self.shapes.annotate_member(e, key.offset()))?
        };
        let mut ty = present_type(ctx, receiver.get_type(ctx));
        if ty.deref(ctx).is::<NeverType>() {
            return self.defined(ctx, receiver).map(Some);
        }
        if dynamic {
            ty = JsonType::get(ctx).into();
        }
        let value = match access {
            Access::Read => {
                return self
                    .read_member(ctx, site, receiver, key, resolution)
                    .map(|(v, _)| v);
            }
            Access::Assign(expr) => {
                if let Some(SiteResolution::Accessor(MemberCall::Set(id))) = resolution {
                    let signature = self.definitions.solved.instance(id)?;
                    let value = if let Some(param) = signature.params.get(1) {
                        Some(self.expression_with(ctx, expr, Some(param.binding.carrier))?)
                    } else {
                        self.discard_function_operand(ctx, expr)?;
                        None
                    };
                    let object = self.defined(ctx, receiver)?;
                    self.call_values(ctx, signature, std::iter::once(object).chain(value))?;
                    return Ok(value);
                }
                let payload = if crate::lower::value_unions::is_value_union(ctx, ty) {
                    Some(
                        perry_mir::VariantType::of(ctx, ty)
                            .to_diag(ctx)?
                            .case("object")
                            .flatten()
                            .ok_or_else(|| {
                                diag!(
                                    codes::TYPE_MISMATCH,
                                    "property write requires a record alternative"
                                )
                            })?,
                    )
                } else {
                    None
                };
                let slot = self.member_slot(ctx, site, payload.unwrap_or(ty), key)?;
                let value = self.assigned_value(&slot, ctx, expr)?;
                // PutValue checks the base and private brand after evaluating the RHS.
                let mut object = self.defined(ctx, receiver)?;
                if let Some(payload) = payload {
                    object = self
                        .mir
                        .emit_value(perry_mir::VariantPayloadOp::new(ctx, object, payload), ctx);
                }
                self.write_reference(slot, ctx, object, value)?
            }
            Access::Update { op, prefix, strict } => {
                let slot = if let Some(SiteResolution::Accessor(call)) = resolution {
                    Member::Accessors { call, strict }
                } else {
                    self.member_slot(ctx, site, ty, key)?
                };
                let object = self.defined(ctx, receiver)?;
                let previous = self.read_reference(&slot, ctx, object)?;
                let (old, next) = self.numeric_update(ctx, previous, op)?;
                self.write_reference(slot, ctx, object, next)?;
                if prefix { next } else { old }
            }
            Access::Delete => self.delete_operator(ctx, receiver, key)?,
        };
        Ok(Some(value))
    }

    pub(super) fn string_length(&mut self, ctx: &mut Context, string: Value) -> Value {
        let length = self.mir.emit_value(StringLenOp::new(ctx, string), ctx);
        self.mir.emit_value(
            NumericCastOp::new(ctx, length, FP64Type::get(ctx).into()),
            ctx,
        )
    }

    pub(super) fn member_key(
        &mut self,
        ctx: &mut Context,
        key: hir_compat::MemberKey<'s>,
    ) -> Result<Value> {
        match key {
            hir_compat::MemberKey::Named(name, _) => Ok(self.mir.string(ctx, name)),
            hir_compat::MemberKey::Computed(expr, _) => self.dynamic_operand(ctx, expr),
        }
    }

    pub(super) fn read_member(
        &mut self,
        ctx: &mut Context,
        site: &'s Expr,
        value: Value,
        key: MemberKey<'s>,
        resolution: Option<SiteResolution>,
    ) -> Result<(Option<Value>, Value)> {
        let mut receiver = value;
        let result = match resolution {
            Some(SiteResolution::MissingProperty) => {
                self.receiver(ctx, site, value, key.offset())?;
                self.absent_literal(ctx, Absent::Undefined, None).map(Some)
            }
            Some(SiteResolution::Accessor(MemberCall::Get(getter))) => {
                let object = self.defined(ctx, value)?;
                self.call_values(
                    ctx,
                    self.definitions.solved.instance(getter)?,
                    std::iter::once(object),
                )
            }
            Some(SiteResolution::DynamicMember) => {
                let slot = self.member_slot(ctx, site, JsonType::get(ctx).into(), key)?;
                let object = self.receiver(ctx, site, value, key.offset())?;
                receiver = self.box_json(ctx, object)?;
                self.read_reference(&slot, ctx, receiver).map(Some)
            }
            _ => match key {
                MemberKey::Named(name, offset) => {
                    self.property_of_value(ctx, site, value, name, offset)
                }
                MemberKey::Computed(index, _) => {
                    let ty = present_type(ctx, value.get_type(ctx));
                    if ty.deref(ctx).is::<StringType>() {
                        let i = self.index(ctx, index)?;
                        let object = self.defined(ctx, value)?;
                        Ok(self.intrinsic(ctx, Intrinsic::StringIndex, vec![object, i]))
                    } else {
                        let member = self.member_slot(ctx, site, ty, key)?;
                        let object = self.defined(ctx, value)?;
                        self.read_reference(&member, ctx, object)
                    }
                }
            }
            .map(Some),
        };
        result
            .map(|read| (read, receiver))
            .map_err(|e| self.shapes.annotate_member(e, key.offset()))
    }

    pub(super) fn dynamic_property(
        &mut self,
        ctx: &mut Context,
        object: Value,
        key: Value,
        assigned: Option<Value>,
    ) -> Result<Value> {
        let object = self.box_json(ctx, object)?;
        if key.get_type(ctx).deref(ctx).is::<JsonType>() {
            let write = self.mir.boolean(ctx, assigned.is_some());
            self.intrinsic_void(
                ctx,
                VoidIntrinsic::JsonCheckKeyBase,
                vec![object, key, write],
            );
        }
        let key = self.primitive_operand(ctx, key, "string")?;
        let key = self.box_json(ctx, key)?;
        let assigned = match assigned {
            Some(v) => Some(self.box_json(ctx, v)?),
            None => None,
        };
        use perry_input::services::Runtime;
        let (op, argument) = match assigned {
            Some(value) => (Runtime::AssignProperty, value),
            None => (Runtime::OrdinaryGet, object),
        };
        if let Some(value) = self.runtime_call(ctx, op, &[object, key, argument])? {
            return Ok(value);
        }
        let resolve = self.mir.boolean(ctx, false);
        Ok(match assigned {
            Some(value) => self.intrinsic(
                ctx,
                Intrinsic::JsonPropertyWrite,
                vec![object, key, value, resolve],
            ),
            None => self.intrinsic(ctx, Intrinsic::JsonPropertyRead, vec![object, key, resolve]),
        })
    }

    pub(super) fn named_property(
        &mut self,
        ctx: &mut Context,
        value: Value,
        name: &str,
    ) -> Result<Value> {
        let key = self.mir.string(ctx, name);
        self.dynamic_property(ctx, value, key, None)
    }

    pub(super) fn property_of_value(
        &mut self,
        ctx: &mut Context,
        site: &'s Expr,
        value: Value,
        property: &'s str,
        byte_offset: u32,
    ) -> Result<Value> {
        let value = self.receiver(ctx, site, value, byte_offset)?;
        let ty = value.get_type(ctx);
        if crate::lower::value_unions::is_value_union(ctx, ty) {
            return self.value_union_member(ctx, value, property);
        }
        Ok(match (kind(ctx, value)?, property) {
            (Kind::Json, field) => self.named_property(ctx, value, field)?,
            (kind, "length") if let Some(ops) = perry_mir::TypedArrayOps::of(kind) => {
                self.intrinsic(ctx, ops.length, vec![value])
            }
            (Kind::String, "length") => self.string_length(ctx, value),
            (Kind::Array, field) if let Some((_, v_ty, _)) = dict_entry_types(ctx, ty) => {
                let key = self.mir.string(ctx, field);
                self.kv_get(ctx, value, key, v_ty)?
            }
            (Kind::Array, "length") => self.mir.array_length(ctx, value),
            (Kind::Variant, field) => self.variant_member(ctx, site, value, field)?,
            (Kind::Record, "length")
                if let Some(record) = perry_mir::typed::<RecordType>(ctx, ty)
                    && record.deref(ctx).kind() == RecordKind::Tuple =>
            {
                let len = record.deref(ctx).fields().to_diag(ctx)?.len();
                self.mir.number(ctx, len as f64)
            }
            (Kind::Record | Kind::Regex, field) => {
                let member =
                    self.member_slot(ctx, site, ty, MemberKey::Named(field, byte_offset))?;
                self.read_reference(&member, ctx, value)?
            }
            (receiver_kind, property) => bail_unsupported!(
                "property {property} is not supported on {} yet",
                receiver_kind.label()
            ),
        })
    }

    /// The value of a record field read: `undefined` normalized, 64-bit integers as bigint.
    pub(super) fn field_read(&mut self, ctx: &mut Context, op: FieldGetOp) -> Result<Value> {
        let loaded = self.mir.emit_value(op, ctx);
        let ty = loaded.get_type(ctx);
        let loaded = if admits_undefined(ctx, ty) {
            let is_undef = self.mir.emit_value(
                IsAbsentOp::new(ctx, perry_mir::Absence::Undefined, loaded),
                ctx,
            );
            let undef = self.mir.emit_value(UndefinedOp::with_type(ctx, ty), ctx);
            self.choose(ctx, ty, is_undef, |_, _| Ok(undef), |_, _| Ok(loaded))?
        } else {
            loaded
        };
        Ok(self.bigint_view(ctx, loaded))
    }

    /// The value before and after `++` or `--` of a number or bigint `value`.
    pub(super) fn numeric_update(
        &mut self,
        ctx: &mut Context,
        value: Value,
        op: &BinaryOp,
    ) -> Result<(Value, Value)> {
        let op = match op {
            BinaryOp::Add => BinaryKind::Add,
            BinaryOp::Sub => BinaryKind::Sub,
            _ => bail_internal!("invalid property update"),
        };
        let [old, next] = self.map_numeric(ctx, value, |b, ctx, old, bigint| {
            let one = if bigint {
                b.bigint_constant(ctx, 1)
            } else {
                b.mir.number(ctx, 1.0)
            };
            Ok([old, b.mir.binary(ctx, op, old, one)])
        })?;
        Ok((old, next))
    }
}
