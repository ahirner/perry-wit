use super::property::{Edit, Needs, Property, Reach};
use super::{IdxVec, InstanceId, LocalId, Ty};
use crate::engine::types::{TyKind, TypeTable};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Place {
    Object(Ty, Reach),
    Parameter(u32),
    Receiver,
    Fresh,
    Dynamic,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Stored {
    Type(Ty),
    Parameter(u32),
}

impl Place {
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

    pub(super) fn stores(self, ty: Ty) -> Stored {
        match self {
            Self::Parameter(i) if ty == Ty::DYNAMIC => Stored::Parameter(i),
            _ => Stored::Type(ty),
        }
    }
}

impl Stored {
    pub(super) fn storage(self, reach: Reach, edit: Edit, types: &TypeTable) -> (Ty, Needs) {
        let ty = match self {
            Self::Type(ty) => ty,
            Self::Parameter(_) => Ty::DYNAMIC,
        };
        (ty, Needs::of(reach, edit, types))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Write {
    Edit(Place, Edit, Stored),
    Local(LocalId),
    Reentry,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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

impl Places {
    pub(super) fn of(types: &TypeTable, ty: Ty, fallback: Place) -> Self {
        let mut places = Self::Empty;
        let arms = types.alternatives(ty);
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

    fn record(&mut self, types: &TypeTable, ty: Ty) {
        let targets = types.alternatives(ty);
        for &target in targets {
            if types.may_reference(target) {
                self.push(Place::Object(types.canonical(target), Reach::Dynamic));
            }
        }
    }

    pub(super) fn push(&mut self, place: Place) {
        match self {
            Self::One([first]) => *self = Self::Many(vec![*first, place]),
            Self::Empty => *self = Self::One([place]),
            Self::Many(rest) => rest.push(place),
        }
    }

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

impl Actual {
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

const MISSING: Actual = Actual {
    places: Places::One([Place::Fresh]),
    key: Property::Any,
    stored: Stored::Type(Ty::VOID),
};
const UNKNOWN: Actual = Actual {
    places: Places::One([Place::Dynamic]),
    key: Property::Any,
    stored: Stored::Type(Ty::DYNAMIC),
};

impl Call {
    fn actual(&self, position: u32) -> &Actual {
        match self.args.get(position as usize) {
            Some(arg) => arg,
            None if (position as usize) < self.fixed => &MISSING,
            None => &UNKNOWN,
        }
    }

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
        for &target in places {
            let edit = Write::Edit(target, (change, key), stored);
            pending.push((self.caller, (edit, when)));
        }
    }
}

const DISTINCT_WRITES: usize = 64;

/// Retained effects wake callers. Even a write covered by reentry has to reach the heap.
pub(super) struct Added {
    pub(super) kept: Vec<Effect>,
    pub(super) summarized: Vec<Effect>,
}

impl Added {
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
    pub(super) fn register(&mut self) {
        self.functions.push(Vec::new());
        self.callers.push(Vec::new());
    }

    /// Records the effects and those that follow from them.
    pub(super) fn include(&mut self, owed: Vec<Effect>) -> Added {
        let mut pending = owed;
        let mut added = Added {
            kept: Vec::new(),
            summarized: Vec::new(),
        };
        while let Some((function, effect)) = pending.pop() {
            if self.functions[function].contains(&effect) {
                continue;
            }
            if let Some(summary) = added.publish(function, &self.functions[function], effect) {
                pending.push((function, summary));
                continue;
            }
            let callers = &self.callers[function];
            for call in callers {
                call.import(effect, &mut pending);
            }
            self.functions[function].push(effect);
        }
        added
    }

    pub(super) fn link(&mut self, call: Rc<Call>) -> Added {
        let mut owed = Vec::new();
        let effects = &self.functions[call.callee];
        for &effect in effects {
            call.import(effect, &mut owed);
        }
        self.callers[call.callee].push(call);
        self.include(owed)
    }

    pub(super) fn all(&self, function: InstanceId) -> &[(Write, When)] {
        &self.functions[function]
    }
}
