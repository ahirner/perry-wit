use super::{Provenance, Value, sites::Site};
use crate::engine::relation::{Action, Binding, Flow, Place};

#[derive(Clone, Copy)]
pub(super) struct Actuals<'a> {
    pub(super) site: Site,
    pub(super) receiver: Provenance,
    pub(super) function: Provenance,
    pub(super) reject: Option<Provenance>,
    pub(super) args: &'a [Value],
    pub(super) spread: Option<usize>,
}

/// An array spread stands for any number of arguments. Only the prefix has fixed positions.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.0@ == fixed(args@, spread), out.1 == if spread is None { Some(args.len()) } else { None }))]
pub(super) fn supplied<T>(args: &[T], spread: Option<usize>) -> (&[T], Option<usize>) {
    match spread {
        Some(i) => (&args[..i.min(args.len())], None),
        None => (args, Some(args.len())),
    }
}

impl<'a> Actuals<'a> {
    pub(super) fn plain(site: Site, args: &'a [Value]) -> Self {
        Self {
            site,
            args,
            receiver: Provenance::EMPTY,
            function: Provenance::EMPTY,
            spread: None,
            reject: None,
        }
    }

    pub(super) fn arguments(self, args: &'a [Value], spread: Option<usize>) -> Self {
        Self {
            args,
            spread,
            ..self
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == if i < self.prefix().len() { Some(self.prefix()[i as int]) } else { None }))]
    pub(super) fn fixed(self, i: u32) -> Option<Value> {
        supplied(self.args, self.spread).0.get(i as usize).copied()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == self.args@.skip(vstd::math::min(i as int, self.prefix().len() as int))))]
    pub(super) fn rest(self, i: u32) -> &'a [Value] {
        let start = (i as usize).min(supplied(self.args, self.spread).0.len());
        &self.args[start..]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.copied(receiver, source, dest, out)))]
    pub(super) fn scalar_effect(
        self,
        receiver: Option<u32>,
        source: u32,
        dest: Value,
    ) -> Option<Flow<Value>> {
        let binding = Binding {
            places: supplied(self.args, self.spread).0,
            receiver: Value::dynamic(self.receiver),
            result: dest,
            thrown: dest,
            escaped: dest,
        };
        let action = match receiver {
            Some(target) => Action::Write(target as usize, source as usize),
            None => Action::Return(source as usize),
        };
        binding.apply_summary(action)
    }
}

use super::property::Members;
use crate::engine::types::OriginId;

impl Actuals<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.copies(effect,out)))]
    pub(super) fn element_copy(self, effect: Flow<Place>) -> Option<Flow<OriginId>> {
        let missing = Value::dynamic(Provenance::Pending);
        let outer = Binding {
            places: supplied(self.args, self.spread).0,
            receiver: Value::dynamic(self.receiver),
            result: missing,
            thrown: missing,
            escaped: missing,
        };
        let inner = Binding {
            places: &[effect.target, effect.source],
            receiver: Place::Receiver,
            result: Place::Result,
            thrown: Place::Exception,
            escaped: Place::Outside,
        };
        proof_decl! {
            let ghost edge = effect;
            assert(crate::relation::evaluates(inner.env(), Action::Write(0,1), Some(edge)));
        }
        let edge = outer.through(&inner, Action::Write(0, 1))?;
        let (Provenance::Known(Members::One(source)), Provenance::Known(Members::One(target))) =
            (edge.source.origin, edge.target.origin)
        else {
            return None;
        };
        Some(Flow { source, target })
    }
}
