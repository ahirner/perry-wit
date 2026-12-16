//! MIR representation of instantiated frontend declarations.
use super::*;
use crate::hir_compat::INTERSECTION;
use crate::shapes::generics::{Declaration, Query, Resolver};

impl<'h> Shapes<'h, Preparing<'_>> {
    /// The MIR type of `base<arguments>`: missing arguments take their declared defaults,
    /// and each distinct instantiation is one named record (or the aliased type).
    pub(super) fn generic(
        &mut self,
        ctx: &Context,
        written: InstanceKey,
        declaration: Option<Declaration<'h>>,
    ) -> Result<TypeHandle> {
        if self
            .decls
            .symbol(written.0)
            .and_then(|s| s.reflective)
            .is_some()
        {
            return Ok(perry_mir::JsonType::get(ctx).into());
        }
        let mut resolver = Resolver::new(ctx, self.decls, self.types.source);
        let (base, args) = written;
        let base = base.get(ctx).as_str();
        let (key, value) = if let Some(declaration) = declaration {
            let app = resolver.application(declaration, written, 0)?;
            if app.native_base.is_some() {
                return Ok(perry_mir::JsonType::get(ctx).into());
            }
            (app.key, app.ty)
        } else {
            let arguments = resolver.types.ty_slice(args).to_vec();
            let value = match base {
                "Exclude" | "Extract" | "NonNullable" => resolver.utility_type(base, &arguments, 0),
                _ if crate::shapes::generics::record_utility(base) => resolver
                    .utility(base, &arguments, Query::Record, 0)
                    .map(|(ty, _)| ty),
                _ => bail_diag!(
                    codes::UNSUPPORTED_TYPE,
                    "unresolved generic type {base} is not supported yet"
                ),
            }
            .ok_or_else(|| {
                if base == INTERSECTION {
                    return diag!(
                        codes::UNSUPPORTED_TYPE,
                        "intersections require a branded primitive or closed records with compatible shared fields"
                    );
                }
                diag!(
                    codes::UNSUPPORTED_TYPE,
                    "could not resolve utility type {base}"
                )
            })?;
            (written, value)
        };
        let application = (ShapeKey::Application(key), self.types.wit_input);
        if let Some(&Some(ty)) = self.types.projections.get(&application) {
            return Ok(ty);
        }
        ensure_diag!(
            self.types.applications.len() < 128,
            codes::UNSUPPORTED_TYPE,
            "generic type instantiation expands indefinitely: {base}"
        );
        let record = match self.types.source.kind(value) {
            TyKind::Union(arms) => {
                let arms = self.types.source.ty_slice(arms).to_vec();
                self.discriminated_record(ctx, &arms)
            }
            _ => self.types.source.closed_record(value),
        };
        let alias = record.is_none().then_some(key);
        if alias.is_some()
            && self
                .types
                .applications
                .iter()
                .rev()
                .take_while(|entry| entry.is_some())
                .any(|&entry| entry == alias)
        {
            bail_diag!(
                codes::TYPE_MISMATCH,
                "nonproductive recursive type alias {base}"
            );
        }
        self.types.applications.push(alias);
        let result = if let Some(props) = record {
            let class = match declaration {
                Some(Declaration::Class(class)) => Some((key, class)),
                _ => None,
            };
            self.declared_record(ctx, props, class)
        } else {
            self.resolved_binding(ctx, value).map(|b| b.carrier)
        };
        self.types.applications.pop();
        match &result {
            Ok(ty) => {
                self.types.projections.insert(application, Some(*ty));
            }
            Err(_) => {
                self.types.projections.remove(&application);
            }
        }
        result
    }
}
