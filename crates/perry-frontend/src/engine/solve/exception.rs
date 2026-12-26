//! Transport and conversion of the exceptional values reaching a solved use.
use super::*;
use crate::engine::types::ExceptionSpan;

pub(crate) type ExceptionDisplays = Pool<ExceptionSpan, ExceptionDisplay>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PayloadUse {
    Native,
    Observed,
}

impl<'h> Solver<'h, '_> {
    pub(super) fn observe_exception(&mut self, reason: Ty) {
        for ty in self.types.alternatives(reason).to_vec() {
            match self.types.kind(ty) {
                TyKind::Layout(Layout::Object { .. } | Layout::Array(_)) => {
                    self.mark_exception_observed(ty)
                }
                TyKind::Dynamic | TyKind::Open => self.mark_exception_observed(Ty::OPEN),
                _ => {}
            }
        }
    }

    /// An object that replaces another is observed where the other was.
    pub(super) fn forward_payload(&mut self, ty: Ty) {
        let current = self.types.canonical(ty);
        if current != ty && self.payload_uses.get(&ty) == Some(&PayloadUse::Observed) {
            self.mark_exception_observed(current);
        }
    }

    pub(super) fn mark_exception_observed(&mut self, ty: Ty) {
        if self.payload_uses.insert(ty, PayloadUse::Observed) != Some(PayloadUse::Observed) {
            self.facts.mark(Fact::Exception(ty));
        }
    }

    pub(super) fn record_throw(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        reason: Ty,
    ) -> Result<()> {
        self.box_function(s.inst, expr, reason);
        let receiver = self.exception_payload(s.inst, reason);
        self.site_mut(s.inst, expr)?.throw_payload = receiver;
        Ok(())
    }

    pub(super) fn exception_payload(&mut self, reader: InstanceId, reason: Ty) -> Option<Ty> {
        if self.caught_reason(reason).is_some() {
            return None;
        }
        let receiver = self.settled(reason);
        self.facts
            .subscriptions
            .read(reader, Fact::Exception(Ty::OPEN));
        self.facts
            .subscriptions
            .read(reader, Fact::Exception(receiver));
        let eligible = match self.types.layout(receiver) {
            Some(Layout::Array(_)) => true,
            Some(Layout::Object { props, index: None }) => {
                self.types.object_slice(props).iter().all(|field| {
                    match self.types.name_str(field.name) {
                        "__proto__" => false,
                        "toString" => {
                            matches!(
                                self.types.layout(field.ty),
                                Some(Layout::Function(Callee::Body(_)))
                            )
                        }
                        _ => true,
                    }
                })
            }
            _ => false,
        };
        if eligible
            && self.payload_uses.get(&receiver) != Some(&PayloadUse::Observed)
            && !self.payload_uses.contains_key(&Ty::OPEN)
        {
            if self
                .payload_uses
                .insert(receiver, PayloadUse::Native)
                .is_none()
            {
                self.facts.mark(Fact::Exception(receiver));
            }
            Some(receiver)
        } else {
            self.escape_thrown(reason);
            None
        }
    }

    pub(super) fn plan_exception_display(
        &mut self,
        s: &mut EvalState,
        expr: &'h Expr,
        reasons: Ty,
    ) -> Result<()> {
        if reasons == Ty::OPEN {
            self.observe_exception(reasons);
        }
        let mut cases = Vec::new();
        self.facts
            .subscriptions
            .read(s.inst, Fact::Exception(Ty::OPEN));
        for i in 0..self.types.alternatives(reasons).len() {
            let ty = self.types.alternatives(reasons)[i];
            let receiver = self.settled(ty);
            self.facts
                .subscriptions
                .read(s.inst, Fact::Exception(receiver));
            if self.payload_uses.contains_key(&Ty::OPEN)
                || self.payload_uses.get(&receiver) != Some(&PayloadUse::Native)
            {
                continue;
            }
            let method = match self.types.layout(receiver) {
                Some(Layout::Array(_)) => {
                    let Some(target) = self.primitive_member(s.inst, receiver, "string")? else {
                        self.observe_exception(receiver);
                        continue;
                    };
                    Some(CallTarget::Method(FunctionTarget::Direct(target)))
                }
                Some(Layout::Object { props, .. }) => {
                    if let Some((_, hook)) = self.types.named_field(props, 0, "toString") {
                        let origin = calls::CallOrigin::Callback(
                            expr.byte_offset().unwrap_or_default(),
                            &[],
                        );
                        let (result, target) =
                            self.resolve_invocation(s, hook.ty, Some(receiver), &[], origin)?;
                        if target.is_none()
                            || self.may_be_object(result)
                            || self.types.alternatives(result).contains(&Ty::SYMBOL)
                        {
                            self.observe_exception(receiver);
                            continue;
                        }
                        target
                    } else {
                        None
                    }
                }
                _ => continue,
            };
            if let Some(target) = method {
                let reason = self.call_throws(s.inst, target);
                self.raise_type(reason);
            }
            cases.push(ExceptionDisplay { receiver, method });
        }
        let symbol = self.types.alternatives(reasons).iter().any(|&ty| {
            matches!(
                self.types.kind(ty),
                TyKind::Symbol | TyKind::BoxedReason | TyKind::Dynamic | TyKind::Open
            )
        });
        if let Some(SiteResolution::DisplayException {
            cases: previous,
            symbol: previous_symbol,
        }) = self.site_mut(s.inst, expr)?.resolution
            && symbol == previous_symbol
            && self.exception_displays[previous] == cases
        {
            return Ok(());
        }
        let cases = self.exception_displays.extend(cases);
        self.record_site(
            s.inst,
            expr,
            SiteResolution::DisplayException { cases, symbol },
        );
        Ok(())
    }
}
