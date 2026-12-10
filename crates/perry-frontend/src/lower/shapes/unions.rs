//! Optional, scalar, and discriminated union layouts shared by declarations and solver types.
use super::*;
use crate::engine::types::{LocId, Ty, TyKind, VariantCase};
use crate::shapes::generics::Resolver;

impl Shapes<'_, Preparing<'_>> {
    fn runtime_properties(&self, props: PropertiesId) -> impl Iterator<Item = (&str, Ty)> {
        let types = &self.types.source;

        types
            .object_slice(props)
            .iter()
            .filter(|p| !types.is_zero_sized_func(p.ty, &self.specialization.capture_free))
            .map(|p| (types.name_str(p.name), p.ty))
    }

    pub(super) fn solved_union(
        &mut self,
        ctx: &Context,
        types: &[Ty],
        visiting: &mut Vec<LocId>,
    ) -> Result<TypeHandle> {
        let mut members = Resolver::new(ctx, self.decls, self.types.source).flatten(types, 0);
        let mut absence = None;
        members.retain(|ty| {
            let state = match *ty {
                Ty::VOID => perry_mir::Absence::Undefined,
                Ty::NULL => perry_mir::Absence::Null,
                _ => return true,
            };
            absence = perry_mir::Absence::join_optional(absence, Some(state));
            false
        });
        let inner = match (members.as_slice(), absence) {
            ([], Some(_)) => FP64Type::get(ctx).into(),
            ([one], Some(_)) => self.project_type(ctx, *one, visiting)?.carrier,
            (members, _)
                if members
                    .iter()
                    .all(|ty| matches!(self.types.source.kind(*ty), TyKind::Literal(_))) =>
            {
                StringType::get(ctx).into()
            }
            (members, _) => self.union_layout(ctx, members, visiting)?,
        };
        Ok(absence.map_or(inner, |states| {
            OptionalType::get_with(ctx, inner, states).into()
        }))
    }

    fn union_layout(
        &mut self,
        ctx: &Context,
        members: &[Ty],
        visiting: &mut Vec<LocId>,
    ) -> Result<TypeHandle> {
        let types = &self.types.source;
        if members.iter().any(|&ty| match types.kind(ty) {
            TyKind::ClassInst(id) => self.specialization.bodies.classes[id].reflective,
            TyKind::Named(id) => self.decls.symbol(id).is_some_and(|s| s.reflective),
            _ => ty == Ty::SYMBOL,
        }) {
            return Ok(perry_mir::JsonType::get(ctx).into());
        }
        let scalar = members.iter().any(|&member| {
            matches!(
                types.kind(member),
                TyKind::Number | TyKind::BigInt | TyKind::String | TyKind::Boolean
            ) || types
                .integer_domain(ctx, self.decls, member)
                .is_some_and(|domain| domain.deref(ctx).width() <= 32)
        });
        let mut resolver = Resolver::new(ctx, self.decls, self.types.source);
        let mut has_array = false;
        let mut has_object = false;
        for &member in members {
            let layout = resolver.structure(member).unwrap_or(member);
            match resolver.types.kind(layout) {
                TyKind::Array(_) | TyKind::Tuple(_) => has_array = true,
                TyKind::Cell { kind, .. } if kind.is_array() => has_array = true,
                TyKind::Object { .. } => has_object = true,
                _ => {}
            }
        }
        if has_array && (scalar || has_object) {
            return Ok(perry_mir::JsonType::get(ctx).into());
        }
        let types = &self.types.source;
        if scalar {
            let mut cases = Vec::with_capacity(members.len());
            for member in members {
                let ty = self.project_view(ctx, *member, visiting, false)?;
                ensure_diag!(
                    self.class_of_type(ctx, ty).is_none(),
                    codes::UNSUPPORTED_TYPE,
                    "finite value unions require plain record alternatives"
                );
                let tag = perry_mir::value_tag(ctx, ty).ok_or_else(|| Diagnostic::new(
                    codes::UNSUPPORTED_TYPE,
                    "finite value unions support numbers, bigints, strings, booleans, and one object alternative (a plain record or Uint8Array)",
                ))?;
                if let Some((_, payload)) = cases.iter().find(|(name, _)| name == tag) {
                    ensure_diag!(
                        *payload == Some(ty),
                        codes::UNSUPPORTED_TYPE,
                        "finite value unions require one shape per JavaScript type"
                    );
                } else {
                    cases.push((tag.to_owned(), Some(ty)));
                }
            }
            let variants = perry_mir::VariantType::get(ctx, cases).into();
            return Ok(perry_mir::ValueUnionType::get(ctx, variants).into());
        }
        let has_catch = members.iter().any(|&ty| types.caught_reason(ty).is_some());
        if members.iter().all(|&member| {
            matches!(
                self.types.source.kind(member),
                TyKind::Cell { .. }
                    | TyKind::Array(_)
                    | TyKind::Promise(..)
                    | TyKind::Generic { .. }
                    | TyKind::Caught(_)
            ) || has_catch && matches!(types.kind(member), TyKind::Named(_))
        }) && !members.is_empty()
        {
            let carriers = members
                .iter()
                .map(|&member| self.project_type(ctx, member, visiting).map(|b| b.carrier))
                .collect::<Result<Vec<_>>>()?;
            if let Some((&first, rest)) = carriers.split_first()
                && rest.iter().all(|&ty| ty == first)
            {
                return Ok(first);
            }
            if carriers.iter().all(|&ty| {
                ty.deref(ctx).is::<ArrayType>() || self.collection_box(ctx, ty).is_some()
            }) {
                return Ok(perry_mir::JsonType::get(ctx).into());
            }
        }
        let records = members
            .iter()
            .map(|&ty| {
                let ty = match self.types.source.kind(ty) {
                    TyKind::ClassInst(id) => self.specialization.bodies.classes[id].ty,
                    _ => ty,
                };
                Resolver::new(ctx, self.decls, self.types.source)
                    .record(ty, 0)
                    .ok_or_else(|| {
                        Diagnostic::new(
                            codes::UNSUPPORTED_TYPE,
                            "unions other than tagged object types are not supported yet",
                        )
                    })
            })
            .collect::<Result<Vec<_>>>()?;
        if let Some(payloads) = self.result_payloads(&records) {
            let record = self.types.source.result_record(payloads);
            return Ok(self.project_type(ctx, record, visiting)?.carrier);
        }
        let mut cases = indexmap::IndexMap::with_capacity(records.len());
        for props in records {
            let Some((tag, payload)) = self.variant_case(props) else {
                return Ok(perry_mir::JsonType::get(ctx).into());
            };
            if cases.insert(tag, payload).is_some() {
                return Ok(perry_mir::JsonType::get(ctx).into());
            }
        }
        self.variant_layout(ctx, cases, visiting)
    }

    fn result_payloads(&self, alternatives: &[PropertiesId]) -> Option<[Option<Ty>; 2]> {
        use perry_mir::{RESULT_PAYLOADS, RESULT_TAG};
        if alternatives.len() != 2
            && !matches!(alternatives, [props] if self.runtime_properties(*props).count() == 1)
        {
            return None;
        }
        let mut payloads = [None; 2];
        for &props in alternatives {
            let mut tagged = false;
            for (name, ty) in self.runtime_properties(props) {
                if name == RESULT_TAG && ty == Ty::BOOLEAN {
                    tagged = true;
                } else {
                    let slot = RESULT_PAYLOADS.iter().position(|&field| field == name)?;
                    if payloads[slot].replace(ty).is_some() {
                        return None;
                    }
                }
            }
            if !tagged {
                return None;
            }
        }
        Some(payloads)
    }

    fn variant_case(&self, props: PropertiesId) -> Option<VariantCase> {
        let mut tag = None;
        let mut payload = None;
        for (name, ty) in self.runtime_properties(props) {
            match (name, self.types.source.kind(ty)) {
                ("tag", TyKind::Literal(name)) => tag = Some(name),
                ("val", _) => payload = Some(ty),
                _ => return None,
            }
        }
        Some((tag?, payload))
    }

    pub(super) fn variant_layout(
        &mut self,
        ctx: &Context,
        cases: impl IntoIterator<Item = VariantCase>,
        visiting: &mut Vec<LocId>,
    ) -> Result<TypeHandle> {
        let cases = cases
            .into_iter()
            .map(|(tag, payload)| {
                let ty = payload
                    .map(|ty| self.project_type(ctx, ty, visiting).map(|b| b.carrier))
                    .transpose()?;
                Ok((tag.get(ctx).clone(), ty))
            })
            .collect::<Result<_>>()?;
        Ok(perry_mir::VariantType::get(ctx, cases).into())
    }
}
