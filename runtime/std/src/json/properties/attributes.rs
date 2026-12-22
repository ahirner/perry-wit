// Pure ECMA-262 10.1.6.3 `ValidateAndApplyPropertyDescriptor` and 10.4.2.4 `ArraySetLength`.
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as ArrayLengthModel;

/// Existing own-property state, distinguishing absent slots from present `undefined` data slots.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Current {
    Absent,
    Data {
        enumerable: bool,
        configurable: bool,
        writable: bool,
    },
    Accessor {
        enumerable: bool,
        configurable: bool,
    },
}

/// Exclusive descriptor kind after `ToPropertyDescriptor` rejects mixed data + accessor fields.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum KindPatch<V> {
    Generic,
    Data {
        writable: Option<bool>,
        value: Option<V>,
    },
    Accessor {
        same_get: Option<bool>,
        same_set: Option<bool>,
    },
}

/// Each present value carries its SameValue comparison. Array length carries
/// the converted number until the comparison with the current length.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Patch<V = bool> {
    pub(super) enumerable: Option<bool>,
    pub(super) configurable: Option<bool>,
    pub(super) kind: KindPatch<V>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ResultKind {
    Data { writable: bool, keep_value: bool },
    Accessor { keep_get: bool, keep_set: bool },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Transition {
    NotExtensible,
    CannotRedefine,
    NoOp,
    Apply {
        enumerable: bool,
        configurable: bool,
        kind: ResultKind,
    },
}

/// ECMA-262 10.1.6.3 `ValidateAndApplyPropertyDescriptor` over pure state.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures validates(extensible, current, patch, out)))]
pub(super) fn validate_and_apply(extensible: bool, current: Current, patch: Patch) -> Transition {
    let (old_enum, old_config) = match current {
        Current::Absent if !extensible => return Transition::NotExtensible,
        Current::Absent => (false, false),
        Current::Data {
            enumerable,
            configurable,
            ..
        }
        | Current::Accessor {
            enumerable,
            configurable,
        } => (enumerable, configurable),
    };
    let enumerable = patch.enumerable.unwrap_or(old_enum);
    let configurable = patch.configurable.unwrap_or(old_config);
    let same_flags = enumerable == old_enum && configurable == old_config;
    let fixed = !old_config && !matches!(current, Current::Absent);
    if fixed && !same_flags {
        return Transition::CannotRedefine;
    }

    let (kind, same) = match patch.kind {
        KindPatch::Generic => match current {
            Current::Absent => (
                ResultKind::Data {
                    writable: false,
                    keep_value: false,
                },
                false,
            ),
            Current::Data { writable, .. } => (
                ResultKind::Data {
                    writable,
                    keep_value: true,
                },
                true,
            ),
            Current::Accessor { .. } => (
                ResultKind::Accessor {
                    keep_get: true,
                    keep_set: true,
                },
                true,
            ),
        },
        KindPatch::Data { writable, value } => {
            let previous = match current {
                Current::Data { writable, .. } => Some(writable),
                _ => None,
            };
            let writable = writable.unwrap_or(previous.unwrap_or(false));
            let same_value = !matches!(value, Some(false));
            if fixed
                && (previous.is_none()
                    || (matches!(previous, Some(false)) && (writable || !same_value)))
            {
                return Transition::CannotRedefine;
            }
            (
                ResultKind::Data {
                    writable,
                    keep_value: previous.is_some() && value.is_none(),
                },
                matches!(previous, Some(w) if w == writable) && same_value,
            )
        }
        KindPatch::Accessor { same_get, same_set } => {
            let accessor = matches!(current, Current::Accessor { .. });
            let same =
                accessor && !matches!(same_get, Some(false)) && !matches!(same_set, Some(false));
            if fixed && !same {
                return Transition::CannotRedefine;
            }
            (
                ResultKind::Accessor {
                    keep_get: accessor && same_get.is_none(),
                    keep_set: accessor && same_set.is_none(),
                },
                same,
            )
        }
    };
    if same_flags && same {
        Transition::NoOp
    } else {
        Transition::Apply {
            enumerable,
            configurable,
            kind,
        }
    }
}

pub(super) trait ArrayLengthTarget: ArrayLengthModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.state().len))]
    fn len(&self) -> u32;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.state().writable))]
    fn length_writable(&self) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.dense()))]
    fn dense_length(&self) -> u32;

    #[cfg_attr(verus_keep_ghost, verus_spec(last => requires end <= self.state().len,
        ensures last matches Some(k) ==> k < end,
        forall |j: u32| #![all_triggers]
            self.dense() <= j < end && (self.state().present.contains(j)
            || self.state().pinned.contains(j)) ==> (last matches Some(k) && j <= k)))]
    fn last_index(&self, end: u32) -> Option<u32>;

    /// Attempt to delete own element `index`. Returns `false` if `index` is non-configurable.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires index < old(self).state().len, ensures deleted(old(self).state(), final(self).state(), index, ok)))]
    fn delete_element(&mut self, index: u32) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).state().writable, ensures final(self).state() == old(self).state().with_len(new_len)))]
    fn set_len(&mut self, new_len: u32);

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).state() == old(self).state().frozen()))]
    fn freeze_length(&mut self);
}

/// ECMA-262 10.4.2.4 after conversion of the requested length.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures set_length_result(old(target).state(), final(target).state(), patch, ok)))]
pub(super) fn array_set_length<T: ArrayLengthTarget>(target: &mut T, patch: Patch<u32>) -> bool {
    let old_len = target.len();
    let current = Current::Data {
        enumerable: false,
        configurable: false,
        writable: target.length_writable(),
    };
    let (writable, requested) = match patch.kind {
        KindPatch::Accessor { .. } => return false,
        KindPatch::Generic => (None, old_len),
        KindPatch::Data { writable, value } => (writable, value.unwrap_or(old_len)),
    };
    let checked = Patch {
        enumerable: patch.enumerable,
        configurable: patch.configurable,
        kind: KindPatch::Data {
            writable,
            value: Some(requested == old_len),
        },
    };
    let freeze = match validate_and_apply(true, current, checked) {
        Transition::NoOp => return true,
        Transition::Apply {
            kind: ResultKind::Data { writable, .. },
            ..
        } => !writable,
        _ => return false,
    };
    let mut length = requested;
    if requested < old_len {
        let mut i = old_len;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant length == requested, shrink_inv(old(target).state(), target.state(), requested, i), decreases i))]
        while i > requested {
            let dense = target.dense_length();
            let end = if i <= dense {
                i
            } else {
                match target.last_index(i) {
                    Some(k) => dense.max(k + 1),
                    None => dense,
                }
            };
            if end <= requested {
                break;
            }
            i = end - 1;
            if !target.delete_element(i) {
                length = end;
                break;
            }
        }
    }
    if length != old_len {
        target.set_len(length);
    }
    if freeze {
        target.freeze_length();
    }
    length == requested
}
