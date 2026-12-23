//! An evaluated property reference retains its key through GetValue and PutValue.
use super::*;
use crate::engine::solve::{MemberCall, SiteResolution};
use crate::engine::types::InstanceId;
use crate::lower::collections::dict_entry_types;
use hir_compat::{Access, MemberKey};
use perry_mir::{PrivateAccess, iteration::IterableRecord};
use std::borrow::Cow;

#[derive(Clone, Copy)]
pub(in crate::lower) enum Visibility<'a> {
    Public,
    Hidden,
    Private(hir_compat::PrivateName<'a>),
}

pub(in crate::lower) enum Member<'a> {
    Field(Cow<'a, str>, Visibility<'a>, TypeHandle),
    Dictionary(Value, TypeHandle),
    Element(Value, TypeHandle),
    Typed(Value, &'static perry_mir::TypedArrayOps),
    Length,
    LastIndex,
    UrlPathname,
    Accessors { call: MemberCall, strict: bool },
    Dynamic(Value),
    Private(Value, hir_compat::PrivateName<'a>),
}

impl<'a> Member<'a> {
    pub(in crate::lower) fn definition(
        field: &'a perry_hir::ir::ClassField,
        ty: TypeHandle,
    ) -> Self {
        let visibility = if hir_compat::hidden_field(field) {
            Visibility::Hidden
        } else {
            Visibility::Public
        };
        Self::Field(field.name.as_str().into(), visibility, ty)
    }

    fn assigned(
        &self,
        b: &mut FunctionBuilder<'a, '_>,
        ctx: &mut Context,
        expr: &'a Expr,
    ) -> Result<Value> {
        match *self {
            Self::Field(_, _, ty) | Self::Dictionary(_, ty) | Self::Element(_, ty) => {
                b.expression_with(ctx, expr, Some(ty))
            }
            _ => b.expression(ctx, expr),
        }
    }

    fn check(
        &self,
        b: &mut FunctionBuilder,
        ctx: &mut Context,
        object: Value,
        access: PrivateAccess,
    ) -> Result<()> {
        match *self {
            Self::Private(key, name) => {
                b.private_member(ctx, object, key, name, access);
            }
            Self::Field(ref field, Visibility::Private(name), _) => {
                let test = FieldPresentOp::new(ctx, object, field.to_string()).to_diag(ctx)?;
                let held = b.emit_value(test, ctx);
                b.require_private(ctx, held, name, access);
            }
            _ => {}
        }
        Ok(())
    }

    fn read(&self, b: &mut FunctionBuilder, ctx: &mut Context, object: Value) -> Result<Value> {
        self.check(b, ctx, object, PrivateAccess::Read)?;
        Ok(match *self {
            Self::Field(ref name, _, ty) => {
                let op = FieldGetOp::with_type(ctx, object, name.to_string(), ty).to_diag(ctx)?;
                b.field_read(ctx, op)?
            }
            Self::Accessors { call, .. } => match call.getter() {
                Some(get) => b.read_accessor(ctx, object, get)?,
                None => b.absent_literal(ctx, Absent::Undefined, None)?,
            },
            Self::Dictionary(key, v) => b.kv_get(ctx, object, key, v)?,
            Self::Element(index, _) => {
                let op = ArrayGetOp::new(ctx, object, index).to_diag(ctx)?;
                b.emit_value(op, ctx)
            }
            Self::Typed(index, ops) => b.intrinsic(ctx, ops.get, vec![object, index]),
            Self::Length => b.array_length(ctx, object),
            Self::UrlPathname => b.url_field(ctx, object, "pathname")?,
            Self::LastIndex => b.intrinsic(ctx, Intrinsic::RegexLastIndex, vec![object]),
            Self::Private(key, _) | Self::Dynamic(key) => {
                b.dynamic_property(ctx, object, key, None)?
            }
        })
    }

    pub(in crate::lower) fn write(
        self,
        b: &mut FunctionBuilder,
        ctx: &mut Context,
        object: Value,
        value: Value,
    ) -> Result<Value> {
        self.check(b, ctx, object, PrivateAccess::Write)?;
        match self {
            Self::Field(name, visibility, ty) => {
                let value = b.fit(ctx, value, ty)?;
                let set = if !matches!(visibility, Visibility::Public) {
                    FieldSetOp::private
                } else {
                    FieldSetOp::new
                };
                b.emit(set(ctx, object, name.into_owned(), value), ctx);
                return Ok(b.bigint_view(ctx, value));
            }
            Self::Accessors { call, strict } => {
                if let Some(set) = call.setter() {
                    b.call_values(
                        ctx,
                        b.signatures.solved.instance(set)?,
                        [object, value].into_iter(),
                    )?;
                } else if strict {
                    b.raise_error(
                        ctx,
                        ErrorKind::TypeError,
                        "Cannot set a property with only a getter",
                    );
                }
            }
            Self::Dictionary(key, _) => {
                b.kv_set(ctx, object, key, value)?;
            }
            Self::Element(index, ty) => {
                let stored = b.fit(ctx, value, ty)?;
                b.emit(ArraySetOp::new(ctx, object, index, stored), ctx);
            }
            Self::Typed(index, ops) => {
                let primitive = b.primitive_operand(ctx, value, "number")?;
                let stored = if ops.bigint() {
                    if primitive
                        .get_type(ctx)
                        .deref(ctx)
                        .is::<perry_mir::BigIntType>()
                    {
                        primitive
                    } else {
                        let json = b.box_json(ctx, primitive)?;
                        b.intrinsic(ctx, Intrinsic::JsonToElementBigInt, vec![json])
                    }
                } else {
                    b.convert_number(ctx, primitive, Intrinsic::JsonToNumber)?
                };
                b.intrinsic_void(ctx, ops.set, vec![object, index, stored]);
            }
            Self::Length => b.set_array_length(ctx, object, value)?,
            Self::UrlPathname => {
                let stored = b.display(ctx, value)?;
                b.intrinsic_void(ctx, VoidIntrinsic::UrlSetPathname, vec![object, stored])
            }
            Self::LastIndex => {
                let stored = b.require_number(ctx, value)?;
                b.intrinsic_void(ctx, VoidIntrinsic::RegexSetLastIndex, vec![object, stored])
            }
            Self::Private(key, _) | Self::Dynamic(key) => {
                b.dynamic_property(ctx, object, key, Some(value))?;
            }
        }
        Ok(value)
    }
}

impl<'s> FunctionBuilder<'s, '_> {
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
                MemberKey::Named(name, _) => self.string(ctx, name),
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
                .and_then(|class| class.fields().nth(index))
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
                if let Some(ops) = kind.typed_array() {
                    return Ok(Member::Typed(self.index(ctx, index)?, ops));
                }
                if let Some(record) = perry_mir::typed::<RecordType>(ctx, ty) {
                    if let Some(position) = hir_compat::tuple_position(index) {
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
                if kind == Kind::Url && field == "pathname" {
                    return Ok(Member::UrlPathname);
                }
                if kind == Kind::Regex && field == "lastIndex" {
                    return Ok(Member::LastIndex);
                }
                match perry_mir::typed::<RecordType>(ctx, ty) {
                    Some(shape) => match shape.deref(ctx).kind() {
                        RecordKind::Object => return field_slot(ctx, shape, field.into()),
                        RecordKind::Callable => "function",
                        RecordKind::Iterable(IterableRecord::Collection(kind)) => kind.name(),
                        RecordKind::Tuple | RecordKind::DictionaryEntry => "tuple",
                        RecordKind::Iterable(IterableRecord::Iterator(_)) => "iterator",
                    },
                    None => kind.label(),
                }
            }
        };
        bail_unsupported!("own properties of a statically typed {builtin} are not supported")
    }

    pub(in crate::lower) fn read_accessor(
        &mut self,
        ctx: &mut Context,
        object: Value,
        target: InstanceId,
    ) -> Result<Value> {
        match self.call_values(
            ctx,
            self.signatures.solved.instance(target)?,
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
        let dynamic = matches!(resolution, Some(SiteResolution::DynamicMember(_)));
        let locals = &self.shapes.specialization.instances.locals;
        if let Some((id, expr)) = locals.checked_class_write(reference) {
            let ty = self.local_binding(ctx, id)?.writes.carrier;
            let ty = if dynamic {
                JsonType::get(ctx).into()
            } else {
                present_type(ctx, ty)
            };
            let slot = self.member_slot(ctx, site, ty, key)?;
            let value = slot.assigned(self, ctx, expr)?;
            let object = self.defined_operand(ctx, object)?;
            return slot.write(self, ctx, object, value).map(Some);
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
                    let signature = self.signatures.solved.instance(id)?;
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
                let value = slot.assigned(self, ctx, expr)?;
                // PutValue checks the base and private brand after evaluating the RHS.
                let mut object = self.defined(ctx, receiver)?;
                if let Some(payload) = payload {
                    object = self
                        .emit_value(perry_mir::VariantPayloadOp::new(ctx, object, payload), ctx);
                }
                slot.write(self, ctx, object, value)?
            }
            Access::Update { op, prefix, strict } => {
                let slot = if let Some(SiteResolution::Accessor(call)) = resolution {
                    Member::Accessors { call, strict }
                } else {
                    self.member_slot(ctx, site, ty, key)?
                };
                let object = self.defined(ctx, receiver)?;
                let previous = slot.read(self, ctx, object)?;
                let (old, next) = self.numeric_update(ctx, previous, op)?;
                slot.write(self, ctx, object, next)?;
                if prefix { next } else { old }
            }
            Access::Delete => self.delete_operator(ctx, receiver, key)?,
        };
        Ok(Some(value))
    }

    pub(crate) fn string_length(&mut self, ctx: &mut Context, string: Value) -> Value {
        let length = self.emit_value(StringLenOp::new(ctx, string), ctx);
        self.emit_value(
            NumericCastOp::new(ctx, length, FP64Type::get(ctx).into()),
            ctx,
        )
    }

    pub(in crate::lower) fn member_key(
        &mut self,
        ctx: &mut Context,
        key: hir_compat::MemberKey<'s>,
    ) -> Result<Value> {
        match key {
            hir_compat::MemberKey::Named(name, _) => Ok(self.string(ctx, name)),
            hir_compat::MemberKey::Computed(expr, _) => self.dynamic_operand(ctx, expr),
        }
    }

    pub(in crate::lower) fn read_member(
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
                    self.signatures.solved.instance(getter)?,
                    std::iter::once(object),
                )
            }
            Some(SiteResolution::DynamicMember(_)) => {
                let slot = self.member_slot(ctx, site, JsonType::get(ctx).into(), key)?;
                let object = self.receiver(ctx, site, value, key.offset())?;
                receiver = self.box_json(ctx, object)?;
                slot.read(self, ctx, receiver).map(Some)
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
                        member.read(self, ctx, object)
                    }
                }
            }
            .map(Some),
        };
        result
            .map(|read| (read, receiver))
            .map_err(|e| self.shapes.annotate_member(e, key.offset()))
    }

    pub(in crate::lower) fn dynamic_property(
        &mut self,
        ctx: &mut Context,
        object: Value,
        key: Value,
        assigned: Option<Value>,
    ) -> Result<Value> {
        let object = self.box_json(ctx, object)?;
        if key.get_type(ctx).deref(ctx).is::<JsonType>() {
            let write = self.boolean(ctx, assigned.is_some());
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
        use crate::engine::solve::Runtime;
        let (op, argument) = match assigned {
            Some(value) => (Runtime::AssignProperty, value),
            None => (Runtime::OrdinaryGet, object),
        };
        if let Some(value) = self.runtime_call(ctx, op, &[object, key, argument])? {
            return Ok(value);
        }
        let resolve = self.boolean(ctx, false);
        Ok(match assigned {
            Some(value) => self.intrinsic(
                ctx,
                Intrinsic::JsonPropertyWrite,
                vec![object, key, value, resolve],
            ),
            None => self.intrinsic(ctx, Intrinsic::JsonPropertyRead, vec![object, key, resolve]),
        })
    }

    pub(in crate::lower) fn named_property(
        &mut self,
        ctx: &mut Context,
        value: Value,
        name: &str,
    ) -> Result<Value> {
        let key = self.string(ctx, name);
        self.dynamic_property(ctx, value, key, None)
    }

    fn url_field(&mut self, ctx: &mut Context, value: Value, field: &str) -> Result<Value> {
        if field == "searchParams" {
            return Ok(self.intrinsic(ctx, Intrinsic::UrlSearchParams, vec![value]));
        }
        let index = crate::engine::builtins::URL_STRING_FIELDS
            .iter()
            .position(|&name| name == field)
            .ok_or_else(|| unsupported!("unsupported URL field {field}"))?;
        let index = self.number(ctx, index as f64);
        Ok(self.intrinsic(ctx, Intrinsic::UrlGet, vec![value, index]))
    }

    pub(in crate::lower) fn property_of_value(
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
            (Kind::Url, field) => self.url_field(ctx, value, field)?,
            (kind, "length") if let Some(ops) = kind.typed_array() => {
                self.intrinsic(ctx, ops.length, vec![value])
            }
            (Kind::String, "length") => self.string_length(ctx, value),
            (Kind::Array, field) if let Some((_, v_ty, _)) = dict_entry_types(ctx, ty) => {
                let key = self.string(ctx, field);
                self.kv_get(ctx, value, key, v_ty)?
            }
            (Kind::Array, "length") => self.array_length(ctx, value),
            (Kind::Variant, field) => self.variant_member(ctx, site, value, field)?,
            (Kind::Record, "length")
                if let Some(record) = perry_mir::typed::<RecordType>(ctx, ty)
                    && record.deref(ctx).kind() == RecordKind::Tuple =>
            {
                let len = record.deref(ctx).fields().to_diag(ctx)?.len();
                self.number(ctx, len as f64)
            }
            (Kind::Record | Kind::Regex, field) => self
                .member_slot(ctx, site, ty, MemberKey::Named(field, byte_offset))?
                .read(self, ctx, value)?,
            (receiver_kind, property) => bail_unsupported!(
                "property {property} is not supported on {} yet",
                receiver_kind.label()
            ),
        })
    }

    /// The value of a record field read: `undefined` normalized, 64-bit integers as bigint.
    pub(crate) fn field_read(&mut self, ctx: &mut Context, op: FieldGetOp) -> Result<Value> {
        let loaded = self.emit_value(op, ctx);
        let ty = loaded.get_type(ctx);
        let loaded = if admits_undefined(ctx, ty) {
            let is_undef = self.emit_value(
                IsAbsentOp::new(ctx, perry_mir::Absence::Undefined, loaded),
                ctx,
            );
            let undef = self.emit_value(UndefinedOp::with_type(ctx, ty), ctx);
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
                b.bigint_literal(ctx, "1")?
            } else {
                b.number(ctx, 1.0)
            };
            Ok([old, b.binary(ctx, op, old, one)])
        })?;
        Ok((old, next))
    }
}
