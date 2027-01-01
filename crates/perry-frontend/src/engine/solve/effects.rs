use super::property::{Edit, Needs, Property, Reach};
use super::{IdxVec, InstanceId, LocalId, Ty};
use crate::engine::types::{TyKind, TypeTable};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Place {
    Object(Ty, Reach),
    Parameter(u32),
    Receiver,
    Fresh,
    Dynamic,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Stored {
    Type(Ty),
    Parameter(u32),
}

impl Place {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out == Write::Edit(match self {
            Self::Object(t, _) if t == receiver => Self::Object(t, Reach::Named), _ => self,
        }, edit, match value {
            Some((place, ty)) => place.supplies(ty), None => Stored::Type(Ty::VOID),
        })))]
    pub(super) fn edit(self, receiver: Ty, edit: Edit, value: Option<(Place, Ty)>) -> Write {
        let stored = match value {
            Some((place, ty)) => place.stores(ty),
            None => Stored::Type(Ty::VOID),
        };
        let target = match self {
            Self::Object(ty, _) if ty == receiver => Self::Object(ty, Reach::Named),
            _ => self,
        };
        Write::Edit(target, edit, stored)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.supplies(ty)))]
    pub(super) fn stores(self, ty: Ty) -> Stored {
        match self {
            Self::Parameter(i) if ty == Ty::DYNAMIC => Stored::Parameter(i),
            _ => Stored::Type(ty),
        }
    }
}

impl Stored {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        self matches Stored::Type(ty) ==> out.0 == ty,
        forall |f: Frame, v: Content| #[trigger] f.value(self, v) ==> admits(out.0, v),
        out.1.supports(types, edit, reach)))]
    pub(super) fn storage(self, reach: Reach, edit: Edit, types: &TypeTable) -> (Ty, Needs) {
        let ty = match self {
            Self::Type(ty) => ty,
            Self::Parameter(_) => Ty::DYNAMIC,
        };
        (ty, Needs::of(reach, edit, types))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Write {
    Edit(Place, Edit, Stored),
    Local(LocalId),
    Reentry,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum When {
    BeforeReturn,
    InLaterJob,
}

/// A write that a function performs, itself or through its callees.
pub(super) type Effect = (InstanceId, (Write, When));

#[derive(PartialEq, Eq)]
pub(super) enum Places {
    Empty,
    One([Place; 1]),
    Many(Vec<Place>),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Places {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures names(out@, types, alternatives(types.now(ty)), fallback)))]
    pub(super) fn of(types: &TypeTable, ty: Ty, fallback: Place) -> Self {
        let mut places = Self::Empty;
        let arms = types.alternatives(ty);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant names(places@, types, arms@.take(it.index@), fallback)))]
        for &arm in arms {
            if arm == Ty::BOTTOM || !types.may_reference(arm) {
                continue;
            }
            if let Some(named) = types.receivers(arm) {
                places.record(types, named);
            } else {
                places.push(fallback);
            }
        }
        places
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures records(old(self)@, final(self)@, types, alternatives(types.now(ty)))))]
    fn record(&mut self, types: &TypeTable, ty: Ty) {
        let targets = types.alternatives(ty);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant records(old(self)@, self@, types, targets@.take(it.index@))))]
        for &target in targets {
            if types.may_reference(target) {
                self.push(Place::Object(types.canonical(target), Reach::Dynamic));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@ == old(self)@.push(place)))]
    pub(super) fn push(&mut self, place: Place) {
        match self {
            Self::One([first]) => *self = Self::Many(vec![*first, place]),
            Self::Empty => *self = Self::One([place]),
            Self::Many(rest) => rest.push(place),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == self@))]
    pub(super) fn all(&self) -> &[Place] {
        match self {
            Self::Empty => &[],
            Self::One(a) => a,
            Self::Many(rest) => rest,
        }
    }
}

#[derive(PartialEq, Eq)]
pub(super) struct Actual {
    places: Places,
    key: Property,
    stored: Stored,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Actual {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.projects(types, ty, origin, computed)))]
    pub(super) fn project(types: &TypeTable, ty: Ty, origin: Place, computed: Property) -> Self {
        let places = match Places::of(types, ty, origin) {
            Places::Empty => Places::One([Place::Fresh]),
            places => places,
        };
        let key = match (types.kind(ty), origin) {
            (TyKind::String | TyKind::Dynamic, Place::Parameter(i)) => Property::Argument(i),
            _ => computed,
        };
        Self {
            places,
            key,
            stored: origin.stores(ty),
        }
    }
}

/// An effect targets one argument. Its key and payload can come from other arguments.
#[derive(PartialEq, Eq)]
pub(super) struct Call {
    pub(super) caller: InstanceId,
    pub(super) when: When,
    pub(super) callee: InstanceId,
    pub(super) receiver: Places,
    pub(super) args: Vec<Actual>,
    pub(super) fixed: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
const MISSING: Actual = Actual {
    places: Places::One([Place::Fresh]),
    key: Property::Any,
    stored: Stored::Type(Ty::VOID),
};
#[cfg_attr(verus_keep_ghost, verus_spec)]
const UNKNOWN: Actual = Actual {
    places: Places::One([Place::Dynamic]),
    key: Property::Any,
    stored: Stored::Type(Ty::DYNAMIC),
};

impl Call {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns &self.passed(position)))]
    fn actual(&self, position: u32) -> &Actual {
        match self.args.get(position as usize) {
            Some(arg) => arg,
            None if (position as usize) < self.fixed => &MISSING,
            None => &UNKNOWN,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures self.carries(effect, old(pending)@, final(pending)@)))]
    pub(super) fn import(&self, effect: (Write, When), pending: &mut Vec<Effect>) {
        let when = match self.when {
            When::BeforeReturn => effect.1,
            When::InLaterJob => When::InLaterJob,
        };
        let Write::Edit(place, (change, key), stored) = effect.0 else {
            pending.push((self.caller, (effect.0, when)));
            return;
        };
        let single = [place];
        let places: &[Place] = match place {
            Place::Fresh => return,
            Place::Parameter(position) => self.actual(position).places.all(),
            Place::Receiver => self.receiver.all(),
            Place::Object(..) | Place::Dynamic => &single,
        };
        let key = match key {
            Property::Argument(position) => self.actual(position).key,
            _ => key,
        };
        let stored = match stored {
            Stored::Parameter(position) => self.actual(position).stored,
            _ => stored,
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant self.edits(old(pending)@, pending@, places@.take(it.index@), (change, key), stored, when)))]
        for &target in places {
            let edit = Write::Edit(target, (change, key), stored);
            pending.push((self.caller, (edit, when)));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
const DISTINCT_WRITES: usize = 64;

/// Retained effects wake callers. Even a write covered by reentry has to reach the heap.
pub(super) struct Added {
    pub(super) kept: Vec<Effect>,
    pub(super) summarized: Vec<Effect>,
}

impl Added {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        match out {
            Some(by) => effect != by && within(effect, by) && (effects.len() < DISTINCT_WRITES ==> effects@.contains(by))
                && final(self).kept == old(self).kept && final(self).summarized@ == old(self).summarized@.push((function, effect)),
            None => (bounded(effects@) ==> bounded(effects@.push(effect))) && final(self).summarized == old(self).summarized
                && final(self).kept@ == old(self).kept@.push((function, effect)),
        }))]
    fn publish(
        &mut self,
        function: InstanceId,
        effects: &[(Write, When)],
        effect: (Write, When),
    ) -> Option<(Write, When)> {
        let reentry = (Write::Reentry, effect.1);
        let protected = matches!(
            effect.0,
            Write::Reentry | Write::Edit(Place::Parameter(_) | Place::Receiver, _, _)
        );
        if !protected && (effects.len() >= DISTINCT_WRITES || effects.contains(&reentry)) {
            self.summarized.push((function, effect));
            Some(reentry)
        } else {
            self.kept.push((function, effect));
            None
        }
    }
}

#[derive(Default)]
pub(super) struct Effects {
    functions: IdxVec<InstanceId, Vec<(Write, When)>>,
    callers: IdxVec<InstanceId, Vec<Rc<Call>>>,
}

impl Effects {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).closed(), ensures final(self).closed(), final(self).extends(*old(self)), final(self).size() == old(self).size() + 1))]
    pub(super) fn register(&mut self) {
        self.functions.push(Vec::new());
        self.callers.push(Vec::new());
    }

    /// Records the effects and those that follow from them.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_spec(added => requires old(self).owes(owed@), ensures final(self).closed(), final(self).tells(*old(self), added), forall |x: Effect| #[trigger] owed@.contains(x) ==> final(self).has(x) || added.summarized@.contains(x)))]
    pub(super) fn include(&mut self, owed: Vec<Effect>) -> Added {
        let mut pending = owed;
        let mut added = Added {
            kept: Vec::new(),
            summarized: Vec::new(),
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.owes(pending@), self.tells(*old(self), added), forall |x: Effect| #[trigger] owed@.contains(x) ==> self.has(x) || added.summarized@.contains(x) || pending@.contains(x)))]
        while let Some((function, effect)) = pending.pop() {
            if self.functions[function].contains(&effect) {
                continue;
            }
            if let Some(summary) = added.publish(function, &self.functions[function], effect) {
                pending.push((function, summary));
                continue;
            }
            let callers = &self.callers[function];
            #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant self.owes(pending@.push((function, effect))), forall |i: int| 0 <= i < it.index@ ==> self.serves(pending@.push((function, effect)), *#[trigger] callers@[i], self.effects(function).push(effect)), forall |x: Effect| #[trigger] owed@.contains(x) ==> self.has(x) || added.summarized@.contains(x) || pending@.push((function, effect)).contains(x)))]
            for call in callers {
                call.import(effect, &mut pending);
            }
            self.functions[function].push(effect);
        }
        added
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(added => requires old(self).closed(), call.caller.at() < old(self).size(), call.callee.at() < old(self).size(), ensures final(self).closed(), final(self).makes(call), final(self).tells(*old(self), added), old(self).replayed(*call, added)))]
    pub(super) fn link(&mut self, call: Rc<Call>) -> Added {
        let mut owed = Vec::new();
        let effects = &self.functions[call.callee];
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant self.serves(owed@, *call, effects@.take(it.index@)), forall |x: Effect| #[trigger] owed@.contains(x) ==> x.0 == call.caller))]
        for &effect in effects {
            call.import(effect, &mut owed);
        }
        self.callers[call.callee].push(call);
        self.include(owed)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(effects => requires self.closed(), function.at() < self.size(), ensures forall |x: (Write, When)| effects@.contains(x) == #[trigger] self.has((function, x))))]
    pub(super) fn all(&self, function: InstanceId) -> &[(Write, When)] {
        &self.functions[function]
    }
}
