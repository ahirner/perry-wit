use super::property::{Edit, Property};
use super::{IdxVec, InstanceId, LocalId, Ty};
use crate::engine::types::ExprIdx;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Place {
    Object(Ty),
    Parameter(u32),
    Receiver,
    Fresh,
    Dynamic,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Stored {
    Placed,
    Type(Ty),
    Parameter(u32),
}

impl Stored {
    pub(super) fn ty(self) -> Ty {
        match self {
            Self::Type(ty) => ty,
            Self::Placed | Self::Parameter(_) => Ty::DYNAMIC,
        }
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Actual {
    pub(super) place: Place,
    pub(super) key: Property,
    pub(super) stored: Stored,
}

#[derive(PartialEq, Eq)]
pub(super) struct Call {
    pub(super) caller: InstanceId,
    pub(super) site: Option<ExprIdx>,
    pub(super) when: When,
    pub(super) callee: InstanceId,
    pub(super) receiver: Place,
    pub(super) args: Vec<Actual>,
}

impl Call {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns passed(self.args@, position)))]
    fn actual(&self, position: u32) -> Actual {
        match self.args.get(position as usize) {
            Some(actual) => *actual,
            None => Actual {
                place: Place::Dynamic,
                key: Property::Any,
                stored: Stored::Type(Ty::DYNAMIC),
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.carries(effect, out)))]
    pub(super) fn import(&self, effect: (Write, When)) -> Option<(Write, When)> {
        let when = match self.when {
            When::BeforeReturn => effect.1,
            When::InLaterJob => When::InLaterJob,
        };
        let Write::Edit(place, (change, key), stored) = effect.0 else {
            return Some((effect.0, when));
        };
        let place = match place {
            Place::Fresh => return None,
            Place::Parameter(position) => self.actual(position).place,
            Place::Receiver => self.receiver,
            Place::Object(_) | Place::Dynamic => place,
        };
        let key = match key {
            Property::Argument(position) => self.actual(position).key,
            _ => key,
        };
        let stored = match stored {
            Stored::Parameter(position) => self.actual(position).stored,
            _ => stored,
        };
        Some((Write::Edit(place, (change, key), stored), when))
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
                if let Some(effect) = call.import(effect) {
                    pending.push((call.caller, effect));
                }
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
            if let Some(effect) = call.import(effect) {
                owed.push((call.caller, effect));
            }
        }
        self.callers[call.callee].push(call);
        self.include(owed)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(effects => requires self.closed(), function.at() < self.size(), ensures forall |x: (Write, When)| effects@.contains(x) == #[trigger] self.has((function, x))))]
    pub(super) fn all(&self, function: InstanceId) -> &[(Write, When)] {
        &self.functions[function]
    }
}
