//! Project specialized storage types into MIR carriers.
use super::*;
use crate::engine::types::{Callee, Idx, Layout, Ty, TyKind};
use perry_mir::ValueKind as Kind;

impl Shapes<'_, Preparing<'_>> {
    pub(in crate::lower) fn resolved_binding(
        &mut self,
        ctx: &Context,
        ty: Ty,
    ) -> Result<BindingType> {
        let ty = self.types.source.canonical(ty);
        if let Some(&Some(binding)) = self.types.resolved.get(ty.index()) {
            return Ok(binding);
        }
        let binding = self.project_type(ctx, ty, &mut Vec::new())?;
        let column = &mut self.types.resolved;
        if column.len() < ty.index() {
            column.resize(ty.index(), None);
        }
        match column.get_mut(ty.index()) {
            Some(slot) => *slot = Some(binding),
            None => column.push(Some(binding)),
        }
        Ok(binding)
    }
}

impl Shapes<'_> {
    pub(in crate::lower) fn function_result(
        &self,
        ctx: &Context,
        function: &crate::engine::program::InstanceFunction<'_>,
    ) -> Result<Option<BindingType>> {
        let declaration = &self.specialization.templates[function.template];
        let ty = match function.result {
            crate::engine::InstanceResult::Value(ty) => ty,
            // A promise does not carry a static function.
            crate::engine::InstanceResult::ErasedFunction(_) if declaration.is_async => Ty::VOID,
            crate::engine::InstanceResult::ErasedFunction(identity) => {
                let function = self.static_function(ctx, identity);
                return Ok(function.map(BindingType::plain));
            }
        };
        self.solved_result(ty, declaration.is_async)
    }

    pub(in crate::lower) fn solved_result(
        &self,
        ty: Ty,
        is_async: bool,
    ) -> Result<Option<BindingType>> {
        if !is_async {
            return (ty != Ty::VOID)
                .then(|| self.resolved_binding(ty))
                .transpose();
        }
        let inner = match self.types.source.layout(ty) {
            Some(Layout::Promise(inner, _)) => inner,
            _ => ty,
        };
        let settled = self
            .resolved_binding(if inner == Ty::BOTTOM { Ty::VOID } else { inner })?
            .carrier;
        Ok(Some(BindingType::plain(settled)))
    }
}

impl Shapes<'_, Preparing<'_>> {
    pub(super) fn project_type(
        &mut self,
        ctx: &Context,
        ty: Ty,
        visiting: &mut Vec<Ty>,
    ) -> Result<BindingType> {
        let source = &self.types.source;
        let kind = source.kind(ty);
        let object = source.object_of(ty).is_some() && !source.has_record(ty);
        if object {
            let ty = source.canonical(ty);
            if visiting.contains(&ty) {
                return Err(missing_type_annotation());
            }
            visiting.push(ty);
        }
        let binding = self.project_kind(ctx, ty, kind, visiting);
        if object {
            visiting.pop();
        }
        binding
    }

    fn project_kind(
        &mut self,
        ctx: &Context,
        ty: Ty,
        kind: TyKind,
        visiting: &mut Vec<Ty>,
    ) -> Result<BindingType> {
        let promise = |this: &mut Self, inner, visiting: &mut Vec<Ty>| -> Result<TypeHandle> {
            let inner = if inner == Ty::BOTTOM { Ty::VOID } else { inner };
            Ok(PromiseType::get(ctx, this.project_type(ctx, inner, visiting)?.carrier).into())
        };
        let dict = |this: &mut Self, inner, visiting: &mut Vec<Ty>| -> Result<TypeHandle> {
            let value = this.project_type(ctx, inner, visiting)?.carrier;
            let entry = this.positional_record(
                ctx,
                RecordKind::DictionaryEntry,
                [StringType::get(ctx).into(), value],
            )?;
            Ok(ArrayType::get(ctx, entry.into()).into())
        };
        let carrier = match kind {
            TyKind::Open | TyKind::Bottom => return Err(missing_type_annotation()),
            TyKind::Never => perry_mir::NeverType::get(ctx).into(),
            TyKind::Void => perry_mir::void_type(ctx),
            TyKind::Null => OptionalType::get_with(
                ctx,
                perry_mir::NeverType::get(ctx).into(),
                perry_mir::Absence::Null,
            )
            .into(),
            TyKind::BoxedReason => {
                return Err(perry_wit_diagnostics::Diagnostic::internal(
                    "an exception reason summary reached a value layout",
                ));
            }
            TyKind::Symbol
            | TyKind::Layout(Layout::Function(Callee::Constructor(_) | Callee::Declared { .. }))
            | TyKind::Dynamic => perry_mir::JsonType::get(ctx).into(),
            TyKind::Timer => {
                if let Some(timer) = self.types.timer {
                    timer
                } else {
                    let fields = vec![
                        (
                            "cancelled".into(),
                            IntegerType::get(ctx, 1, Signedness::Signless).into(),
                        ),
                        ("signal".into(), perry_mir::AbortSignalType::get(ctx).into()),
                    ];
                    let timer = self
                        .records
                        .fresh(ctx, RecordKind::Object, Some(fields))
                        .to_diag(ctx)?
                        .into();
                    self.types.timer = Some(timer);
                    timer
                }
            }
            TyKind::Regex(_) => perry_mir::RegexType::get(ctx).into(),
            TyKind::WitCarrier(carrier) => carrier,
            TyKind::Variant(span) => {
                let cases = self.types.source.variant_cases(span).to_vec();
                self.variant_layout(ctx, cases, visiting)?
            }
            TyKind::Integer(domain) => {
                return Ok(BindingType::integer(
                    ctx,
                    perry_mir::integer_type(ctx, domain),
                ));
            }
            TyKind::Native(home) => perry_mir::native_value_type(ctx, home)
                .ok_or_else(|| self.unsupported_name(home.name()))?,
            TyKind::Layout(Layout::Instance { class: id, .. }) => self.class_record(ctx, id)?,
            TyKind::Layout(Layout::Array(elem)) => {
                ArrayType::get(ctx, self.project_type(ctx, elem, visiting)?.carrier).into()
            }
            TyKind::Layout(Layout::Promise(inner, _)) => promise(self, inner, visiting)?,
            TyKind::Layout(layout @ (Layout::Tuple(span) | Layout::Sequence(span, _))) => {
                let kind = match layout {
                    Layout::Sequence(_, length) => RecordKind::Sequence(length),
                    _ => RecordKind::Tuple,
                };
                let elements = self.types.source.ty_slice(span).to_vec();
                let fields = elements
                    .into_iter()
                    .map(|elem| Ok(self.project_type(ctx, elem, visiting)?.expected_type(ctx)))
                    .collect::<Result<Vec<_>>>()?;
                self.positional_record(ctx, kind, fields)?.into()
            }
            TyKind::Layout(Layout::Record(props)) => {
                let props = self.types.source.carrier(ty).unwrap_or(props);
                self.structural_record(ctx, props)?
            }
            TyKind::Layout(Layout::Dictionary(Ty::DYNAMIC)) => perry_mir::JsonType::get(ctx).into(),
            TyKind::Layout(Layout::Dictionary(item)) => dict(self, item, visiting)?,
            TyKind::Union(_) if let Some(callable) = self.callable_type(ctx, ty)? => callable,
            TyKind::Caught(_) => perry_mir::ExceptionType::get(ctx).into(),
            TyKind::Layout(Layout::Collection { class, slots }) => {
                self.collection_carrier(ctx, class, slots, visiting)?
            }
            TyKind::JsonLiteral(name) => perry_mir::JsonLiteralType::get(
                ctx,
                pliron::builtin::attributes::StringAttr::from(name.get(ctx).as_str()),
            )
            .into(),
            TyKind::JsonChoice(span) => {
                let arms = self.types.source.ty_slice(span).to_vec();
                let members = arms
                    .into_iter()
                    .map(|arm| match self.types.source.layout(arm) {
                        Some(Layout::Dictionary(item)) => dict(self, item, visiting),
                        _ => Ok(self.project_type(ctx, arm, visiting)?.expected_type(ctx)),
                    })
                    .collect::<Result<Vec<_>>>()?;
                perry_mir::JsonChoiceType::get(ctx, members).into()
            }
            TyKind::Union(span) => {
                let members = self.types.source.ty_slice(span).to_vec();
                self.solved_union(ctx, &members, visiting)?
            }
            _ => match kind.direct() {
                Some(Kind::Number) => FP64Type::get(ctx).into(),
                Some(Kind::BigInt) => perry_mir::BigIntType::get(ctx).into(),
                Some(Kind::String) => StringType::get(ctx).into(),
                Some(Kind::Boolean) => IntegerType::get(ctx, 1, Signedness::Signless).into(),
                Some(Kind::Callable) => self.callable_type(ctx, ty)?.ok_or_else(|| {
                    perry_wit_diagnostics::Diagnostic::internal("missing function value layout")
                })?,
                _ => perry_wit_diagnostics::bail_internal!("missing value layout"),
            },
        };
        Ok(BindingType::plain(carrier))
    }
}
