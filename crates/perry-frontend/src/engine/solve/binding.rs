use super::{
    BoxedId, ClassHome, ClassId, InstanceId, InvocationId, LocalIdx, Provenance, Value,
    property::{Members, Part, Property, Selector},
    sites::{ArgumentPack, Site},
};
use crate::engine::{
    relation::{Action, Binding, Flow, Place},
    types::OriginId,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Port {
    Parameter(u32),
    Pack(ArgumentPack),
    Receiver,
    Binding(LocalIdx),
    Global,
    Class(ClassId, ClassHome),
    Function(BoxedId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Origin<B = Members> {
    Input(InstanceId, Port),
    Alloc(Site),
    Load(Site, Selector, B),
    Invoke(InvocationId),
}

impl Origin {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.base()))]
    fn element_base(self) -> Option<OriginId> {
        match self {
            Self::Load(_, Selector::Member(Part::Data, Property::Element), Members::One(base)) => {
                Some(base)
            }
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.address()))]
    fn input(self) -> Option<(InstanceId, Place)> {
        match self {
            Self::Input(owner, Port::Parameter(i)) => Some((owner, Place::Local(i as usize))),
            Self::Input(owner, Port::Receiver) => Some((owner, Place::Receiver)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Destination {
    Member(u32),
    Storage,
    Return,
    Throw,
    Escape,
}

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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.copied(to.receiver(), source, dest, out)))]
    pub(super) fn scalar_effect(
        self,
        to: Destination,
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
        let i = source as usize;
        let action = match to {
            Destination::Member(target) => Action::Write(target as usize, i),
            Destination::Return => Action::Return(i),
            Destination::Throw => Action::Throw(i),
            Destination::Escape => Action::Escape(i),
            Destination::Storage => {
                let slots = [dest, self.fixed(source)?];
                return Binding {
                    places: &slots,
                    ..binding
                }
                .apply_summary(Action::Assign(0, 1));
            }
        };
        binding.apply_summary(action)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.objects(effect)))]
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
            assert(crate::relation::evaluates(inner.env(), Action::Read(0,1), Some(edge)));
        }
        let edge = outer.through(&inner, Action::Read(0, 1))?;
        let (Provenance::Known(Members::One(source)), Provenance::Known(Members::One(target))) =
            (edge.source.origin, edge.target.origin)
        else {
            return None;
        };
        Some(Flow { source, target })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.instantiated(write)))]
    pub(super) fn element_write(self, write: Flow<Origin>) -> Option<Flow<OriginId>> {
        let (owner, target) = write.target.input()?;
        let (reader, source) = write.source.input()?;
        if owner != reader {
            return None;
        }
        self.element_copy(Flow { source, target })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires loads.obeys_prophetic_iter_laws() && loads.decrease().is_some(), forall |id:OriginId| #[trigger] lookup.requires((id,)), ensures resolved(input, loads.remaining(), destination, lookup, out)))]
pub(super) fn element_effect(
    input: Provenance,
    loads: impl Iterator<Item = Origin>,
    destination: OriginId,
    lookup: impl Fn(OriginId) -> Origin,
) -> Option<Flow<Origin>> {
    let Provenance::Known(_) = input else {
        return None;
    };
    let mut source = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant it.iter.obeys_prophetic_iter_laws(), coherent(it.seq(),it.index@,source)))]
    for load in loads {
        let base = load.element_base()?;
        if let Some(old) = source {
            if old != base {
                return None;
            }
        }
        source = Some(base);
    }
    Some(Flow {
        source: lookup(source?),
        target: lookup(destination),
    })
}
