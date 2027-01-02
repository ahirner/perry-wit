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
    fn assigned_value(&mut self, member: &Member<'_>, expr: &'s Expr) -> Result<Value> {
        match *member {
            Member::Field(_, _, ty) | Member::Dictionary(_, ty) | Member::Element(_, ty) => {
                self.expression_with(expr, Some(ty))
            }
            _ => self.expression(expr),
        }
    }

    fn check_member(
        &mut self,
        member: &Member<'_>,
        object: Value,
        access: PrivateAccess,
    ) -> Result<()> {
        match *member {
            Member::Private(key, name) => {
                self.private_member(object, key, name, access);
            }
            Member::Field(ref field, Visibility::Private(name), _) => {
                let test =
                    FieldPresentOp::new(self.ctx, object, field.to_string()).to_diag(self.ctx)?;
                let held = self.mir.emit_value(test, self.ctx);
                self.require_private(held, name, access);
            }
            _ => {}
        }
        Ok(())
    }

    fn read_reference(&mut self, member: &Member<'_>, object: Value) -> Result<Value> {
        self.check_member(member, object, PrivateAccess::Read)?;
        Ok(match *member {
            Member::Field(ref name, _, ty) => {
                let op = FieldGetOp::with_type(self.ctx, object, name.to_string(), ty)
                    .to_diag(self.ctx)?;
                self.field_read(op)?
            }
            Member::Accessors { call, .. } => match call.getter() {
                Some(get) => self.read_accessor(object, get)?,
                None => self.absent_literal(Absent::Undefined, None)?,
            },
            Member::Dictionary(key, v) => self.kv_get(object, key, v)?,
            Member::Element(index, _) => {
                let op = ArrayGetOp::new(self.ctx, object, index).to_diag(self.ctx)?;
                self.mir.emit_value(op, self.ctx)
            }
            Member::Typed(index, ops) => self.intrinsic(ops.get, vec![object, index]),
            Member::Length => self.mir.array_length(self.ctx, object),
            Member::LastIndex => self.intrinsic(Intrinsic::RegexLastIndex, vec![object]),
            Member::Private(key, _) | Member::Dynamic(key) => {
                self.dynamic_property(object, key, None)?
            }
        })
    }

    pub(super) fn write_reference(
        &mut self,
        member: Member<'_>,
        object: Value,
        value: Value,
    ) -> Result<Value> {
        self.check_member(&member, object, PrivateAccess::Write)?;
        match member {
            Member::Field(name, visibility, ty) => {
                let value = self.fit(value, ty)?;
                let set = if !matches!(visibility, Visibility::Public) {
                    FieldSetOp::private
                } else {
                    FieldSetOp::new
                };
                self.mir
                    .emit(set(self.ctx, object, name.into_owned(), value), self.ctx);
                return Ok(self.bigint_view(value));
            }
            Member::Accessors { call, strict } => {
                if let Some(set) = call.setter() {
                    self.call_values(
                        self.definitions.solved.instance(set)?,
                        [object, value].into_iter(),
                    )?;
                } else if strict {
                    self.raise_error(
                        ErrorKind::TypeError,
                        "Cannot set a property with only a getter",
                    );
                }
            }
            Member::Dictionary(key, _) => {
                self.kv_set(object, key, value)?;
            }
            Member::Element(index, ty) => {
                let stored = self.fit(value, ty)?;
                self.mir
                    .emit(ArraySetOp::new(self.ctx, object, index, stored), self.ctx);
            }
            Member::Typed(index, ops) => {
                let primitive = self.primitive_operand(value, "number")?;
                let stored = if ops.bigint() {
                    if primitive
                        .get_type(self.ctx)
                        .deref(self.ctx)
                        .is::<perry_mir::BigIntType>()
                    {
                        primitive
                    } else {
                        let json = self.box_json(primitive)?;
                        self.intrinsic(Intrinsic::JsonToElementBigInt, vec![json])
                    }
                } else {
                    self.convert_number(primitive, Intrinsic::JsonToNumber)?
                };
                self.intrinsic_void(ops.set, vec![object, index, stored]);
            }
            Member::Length => self.set_array_length(object, value)?,
            Member::LastIndex => {
                let stored = self.require_number(value)?;
                self.intrinsic_void(VoidIntrinsic::RegexSetLastIndex, vec![object, stored])
            }
            Member::Private(key, _) | Member::Dynamic(key) => {
                self.dynamic_property(object, key, Some(value))?;
            }
        }
        Ok(value)
    }

    fn member_slot(
        &mut self,
        site: &'s Expr,
        ty: TypeHandle,
        key: MemberKey<'s>,
    ) -> Result<Member<'s>> {
        let Some(kind) = Kind::of(self.ctx, ty) else {
            bail_unsupported!("unsupported value type")
        };
        let private = hir_compat::Reference::of(site)
            .and_then(|r| hir_compat::PrivateName::of(r.object))
            .map(|(name, _)| name);
        if kind == Kind::Json {
            if let Some(name) = private {
                let key = self.private_symbol(name)?;
                return Ok(Member::Private(key, name));
            }
            return Ok(Member::Dynamic(self.member_key(key)?));
        }
        if let Some((_, v, _)) = dict_entry_types(self.ctx, ty) {
            let key = match key {
                MemberKey::Named(name, _) => self.mir.string(self.ctx, name),
                MemberKey::Computed(expr, _) => self.expression(expr)?,
            };
            return Ok(Member::Dictionary(key, v));
        }
        let field_slot = |ctx: &Context, record: TypedHandle<RecordType>, name: Cow<'s, str>| {
            let slot = record.deref(ctx).field(&name).ok_or_else(|| {
                diag!(
                    codes::TYPE_MISMATCH,
                    "property {name} does not exist on this shape (subset rule R1)"
                )
            })?;
            Ok(if let Some(private) = private {
                Member::Field(name, Visibility::Private(private), slot.ty)
            } else if let Some((field, _)) = self
                .shapes
                .class_records
                .get(&record.into())
                .and_then(|class| class.fields.get(slot.index))
            {
                Member::definition(field, slot.ty)
            } else {
                Member::Field(name, Visibility::Public, slot.ty)
            })
        };
        let builtin = match key {
            MemberKey::Computed(index, _) => {
                if let Some(array) = perry_mir::typed::<ArrayType>(self.ctx, ty) {
                    let element = array.deref(self.ctx).element();
                    return Ok(Member::Element(self.index(index)?, element));
                }
                if let Some(ops) = perry_mir::TypedArrayOps::of(kind) {
                    return Ok(Member::Typed(self.index(index)?, ops));
                }
                if let Some(record) = perry_mir::typed::<RecordType>(self.ctx, ty) {
                    if let Some(position) =
                        self.definitions.plan.instances.locals.tuple_position(index)
                    {
                        let name = if record.deref(self.ctx).kind() == RecordKind::Tuple {
                            format!("_{position}")
                        } else {
                            position.to_string()
                        };
                        return field_slot(self.ctx, record, name.into());
                    }
                    return Ok(Member::Dynamic(self.dynamic_operand(index)?));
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
                match perry_mir::typed::<RecordType>(self.ctx, ty) {
                    Some(shape) => match shape.deref(self.ctx).kind() {
                        RecordKind::Object => return field_slot(self.ctx, shape, field.into()),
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

    pub(super) fn read_accessor(&mut self, object: Value, target: InstanceId) -> Result<Value> {
        match self.call_values(
            self.definitions.solved.instance(target)?,
            std::iter::once(object),
        )? {
            Some(value) => Ok(value),
            None => self.absent_literal(Absent::Undefined, None),
        }
    }

    pub(super) fn reference(
        &mut self,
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
            let ty = self.local_binding(id)?.writes.carrier;
            let ty = if dynamic {
                JsonType::get(self.ctx).into()
            } else {
                present_type(self.ctx, ty)
            };
            let slot = self.member_slot(site, ty, key)?;
            let value = self.assigned_value(&slot, expr)?;
            let object = self.defined_operand(object)?;
            return self.write_reference(slot, object, value).map(Some);
        }
        let receiver = if matches!(object, Expr::ClassRef(_))
            && let Some(field) = self.static_field(object)
        {
            match field {
                StaticField::Class(class, _) => self.class_object(class)?,
                StaticField::Local(id) => {
                    return match access {
                        Access::Read => self.load_local(id),
                        Access::Assign(value) => return self.assign_binding(id, value),
                        Access::Update { op, prefix, .. } => self.update(id, op, prefix),
                        Access::Delete => {
                            let receiver = self.expression(object)?;
                            self.delete_operator(receiver, key)
                        }
                    }
                    .map(Some);
                }
            }
        } else {
            self.expression(object)
                .map_err(|e| self.shapes.annotate_member(e, key.offset()))?
        };
        let mut ty = present_type(self.ctx, receiver.get_type(self.ctx));
        if ty.deref(self.ctx).is::<NeverType>() {
            return self.defined(receiver).map(Some);
        }
        if dynamic {
            ty = JsonType::get(self.ctx).into();
        }
        let value = match access {
            Access::Read => {
                return self
                    .read_member(site, receiver, key, resolution)
                    .map(|(v, _)| v);
            }
            Access::Assign(expr) => {
                if let Some(SiteResolution::Accessor(MemberCall::Set(id))) = resolution {
                    let signature = self.definitions.solved.instance(id)?;
                    let value = if let Some(param) = signature.params.get(1) {
                        Some(self.expression_with(expr, Some(param.binding.carrier))?)
                    } else {
                        self.discard_function_operand(expr)?;
                        None
                    };
                    let object = self.defined(receiver)?;
                    self.call_values(signature, std::iter::once(object).chain(value))?;
                    return Ok(value);
                }
                let payload = if crate::lower::value_unions::is_value_union(self.ctx, ty) {
                    Some(
                        perry_mir::VariantType::of(self.ctx, ty)
                            .to_diag(self.ctx)?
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
                let slot = self.member_slot(site, payload.unwrap_or(ty), key)?;
                let value = self.assigned_value(&slot, expr)?;
                // PutValue checks the base and private brand after evaluating the RHS.
                let mut object = self.defined(receiver)?;
                if let Some(payload) = payload {
                    object = self.mir.emit_value(
                        perry_mir::VariantPayloadOp::new(self.ctx, object, payload),
                        self.ctx,
                    );
                }
                self.write_reference(slot, object, value)?
            }
            Access::Update { op, prefix, strict } => {
                let slot = if let Some(SiteResolution::Accessor(call)) = resolution {
                    Member::Accessors { call, strict }
                } else {
                    self.member_slot(site, ty, key)?
                };
                let object = self.defined(receiver)?;
                let previous = self.read_reference(&slot, object)?;
                let (old, next) = self.numeric_update(previous, op)?;
                self.write_reference(slot, object, next)?;
                if prefix { next } else { old }
            }
            Access::Delete => self.delete_operator(receiver, key)?,
        };
        Ok(Some(value))
    }

    pub(super) fn string_length(&mut self, string: Value) -> Value {
        let length = self
            .mir
            .emit_value(StringLenOp::new(self.ctx, string), self.ctx);
        self.mir.emit_value(
            NumericCastOp::new(self.ctx, length, FP64Type::get(self.ctx).into()),
            self.ctx,
        )
    }

    pub(super) fn member_key(&mut self, key: hir_compat::MemberKey<'s>) -> Result<Value> {
        match key {
            hir_compat::MemberKey::Named(name, _) => Ok(self.mir.string(self.ctx, name)),
            hir_compat::MemberKey::Computed(expr, _) => self.dynamic_operand(expr),
        }
    }

    pub(super) fn read_member(
        &mut self,
        site: &'s Expr,
        value: Value,
        key: MemberKey<'s>,
        resolution: Option<SiteResolution>,
    ) -> Result<(Option<Value>, Value)> {
        let mut receiver = value;
        let result = match resolution {
            Some(SiteResolution::MissingProperty) => {
                let object = self.receiver(site, value, key.offset())?;
                match key {
                    MemberKey::Named(name, _) if let Some(ty) = self.unstored(object, name) => {
                        self.known_property(object, name, ty).map(Some)
                    }
                    _ => self.absent_literal(Absent::Undefined, None).map(Some),
                }
            }
            Some(SiteResolution::Accessor(MemberCall::Get(getter))) => {
                let object = self.defined(value)?;
                self.call_values(
                    self.definitions.solved.instance(getter)?,
                    std::iter::once(object),
                )
            }
            Some(SiteResolution::DynamicMember) => {
                let slot = self.member_slot(site, JsonType::get(self.ctx).into(), key)?;
                let object = self.receiver(site, value, key.offset())?;
                receiver = self.box_json(object)?;
                self.read_reference(&slot, receiver).map(Some)
            }
            _ => match key {
                MemberKey::Named(name, offset) => self.property_of_value(site, value, name, offset),
                MemberKey::Computed(index, _) => {
                    let ty = present_type(self.ctx, value.get_type(self.ctx));
                    if ty.deref(self.ctx).is::<StringType>() {
                        let i = self.index(index)?;
                        let object = self.defined(value)?;
                        Ok(self.intrinsic(Intrinsic::StringIndex, vec![object, i]))
                    } else {
                        let member = self.member_slot(site, ty, key)?;
                        let object = self.defined(value)?;
                        self.read_reference(&member, object)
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
        object: Value,
        key: Value,
        assigned: Option<Value>,
    ) -> Result<Value> {
        let object = self.box_json(object)?;
        if key.get_type(self.ctx).deref(self.ctx).is::<JsonType>() {
            let write = self.mir.boolean(self.ctx, assigned.is_some());
            self.intrinsic_void(VoidIntrinsic::JsonCheckKeyBase, vec![object, key, write]);
        }
        let key = self.primitive_operand(key, "string")?;
        let key = self.box_json(key)?;
        let assigned = match assigned {
            Some(v) => Some(self.box_json(v)?),
            None => None,
        };
        use perry_input::services::Runtime;
        let (op, argument) = match assigned {
            Some(value) => (Runtime::AssignProperty, value),
            None => (Runtime::OrdinaryGet, object),
        };
        if let Some(value) = self.runtime_call(op, &[object, key, argument])? {
            return Ok(value);
        }
        let resolve = self.mir.boolean(self.ctx, false);
        Ok(match assigned {
            Some(value) => self.intrinsic(
                Intrinsic::JsonPropertyWrite,
                vec![object, key, value, resolve],
            ),
            None => self.intrinsic(Intrinsic::JsonPropertyRead, vec![object, key, resolve]),
        })
    }

    pub(super) fn named_property(&mut self, value: Value, name: &str) -> Result<Value> {
        let key = self.mir.string(self.ctx, name);
        self.dynamic_property(value, key, None)
    }

    pub(super) fn property_of_value(
        &mut self,
        site: &'s Expr,
        value: Value,
        property: &'s str,
        byte_offset: u32,
    ) -> Result<Value> {
        let value = self.receiver(site, value, byte_offset)?;
        let ty = value.get_type(self.ctx);
        if crate::lower::value_unions::is_value_union(self.ctx, ty) {
            return self.value_union_member(value, property);
        }
        Ok(match (kind(self.ctx, value)?, property) {
            (Kind::Json, field) => self.named_property(value, field)?,
            (kind, "length") if let Some(ops) = perry_mir::TypedArrayOps::of(kind) => {
                self.intrinsic(ops.length, vec![value])
            }
            (Kind::String, "length") => self.string_length(value),
            (Kind::Array, field) if let Some((_, v_ty, _)) = dict_entry_types(self.ctx, ty) => {
                let key = self.mir.string(self.ctx, field);
                self.kv_get(value, key, v_ty)?
            }
            (Kind::Array, "length") => self.mir.array_length(self.ctx, value),
            (Kind::Variant, field) => self.variant_member(site, value, field)?,
            (Kind::Record, "length")
                if let Some(record) = perry_mir::typed::<RecordType>(self.ctx, ty)
                    && record.deref(self.ctx).kind() == RecordKind::Tuple =>
            {
                let len = record.deref(self.ctx).fields().to_diag(self.ctx)?.len();
                self.mir.number(self.ctx, len as f64)
            }
            (Kind::Record | Kind::Regex, field) => {
                let member = self.member_slot(site, ty, MemberKey::Named(field, byte_offset))?;
                self.read_reference(&member, value)?
            }
            (receiver_kind, property) => bail_unsupported!(
                "property {property} is not supported on {} yet",
                receiver_kind.label()
            ),
        })
    }

    /// The value of a record field read: `undefined` normalized, 64-bit integers as bigint.
    pub(super) fn field_read(&mut self, op: FieldGetOp) -> Result<Value> {
        let loaded = self.mir.emit_value(op, self.ctx);
        let ty = loaded.get_type(self.ctx);
        let loaded = if admits_undefined(self.ctx, ty) {
            let is_undef = self.mir.emit_value(
                IsAbsentOp::new(self.ctx, perry_mir::Absence::Undefined, loaded),
                self.ctx,
            );
            let undef = self
                .mir
                .emit_value(UndefinedOp::with_type(self.ctx, ty), self.ctx);
            self.choose(ty, is_undef, |_| Ok(undef), |_| Ok(loaded))?
        } else {
            loaded
        };
        Ok(self.bigint_view(loaded))
    }

    /// The value before and after `++` or `--` of a number or bigint `value`.
    pub(super) fn numeric_update(&mut self, value: Value, op: &BinaryOp) -> Result<(Value, Value)> {
        let op = match op {
            BinaryOp::Add => BinaryKind::Add,
            BinaryOp::Sub => BinaryKind::Sub,
            _ => bail_internal!("invalid property update"),
        };
        let [old, next] = self.map_numeric(value, |b, old, bigint| {
            let one = if bigint {
                b.bigint_constant(1)
            } else {
                b.mir.number(b.ctx, 1.0)
            };
            Ok([old, b.mir.binary(b.ctx, op, old, one)])
        })?;
        Ok((old, next))
    }
}
