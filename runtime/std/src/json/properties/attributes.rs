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
pub(super) enum KindPatch {
    Generic,
    Data {
        writable: Option<bool>,
        has_value: bool,
        same_value: bool,
    },
    Accessor {
        has_get: bool,
        has_set: bool,
        same_get: bool,
        same_set: bool,
    },
}

/// Pure descriptor patch distinguishing omitted fields (`None`) from explicit `false` (`Some(false)`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Patch {
    pub(super) enumerable: Option<bool>,
    pub(super) configurable: Option<bool>,
    pub(super) kind: KindPatch,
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
    match current {
        Current::Absent => {
            if !extensible {
                return Transition::NotExtensible;
            }
            let enumerable = patch.enumerable.unwrap_or(false);
            let configurable = patch.configurable.unwrap_or(false);
            let kind = match patch.kind {
                KindPatch::Generic => ResultKind::Data {
                    writable: false,
                    keep_value: false,
                },
                KindPatch::Data { writable, .. } => ResultKind::Data {
                    writable: writable.unwrap_or(false),
                    keep_value: false,
                },
                KindPatch::Accessor { .. } => ResultKind::Accessor {
                    keep_get: false,
                    keep_set: false,
                },
            };
            Transition::Apply {
                enumerable,
                configurable,
                kind,
            }
        }
        Current::Data {
            enumerable: cur_e,
            configurable: cur_c,
            writable: cur_w,
        } => {
            if !cur_c
                && (patch.configurable == Some(true)
                    || matches!(patch.enumerable, Some(e) if e != cur_e))
            {
                return Transition::CannotRedefine;
            }
            let enumerable = patch.enumerable.unwrap_or(cur_e);
            let configurable = patch.configurable.unwrap_or(cur_c);
            match patch.kind {
                KindPatch::Generic => {
                    if enumerable == cur_e && configurable == cur_c {
                        Transition::NoOp
                    } else {
                        Transition::Apply {
                            enumerable,
                            configurable,
                            kind: ResultKind::Data {
                                writable: cur_w,
                                keep_value: true,
                            },
                        }
                    }
                }
                KindPatch::Accessor { .. } => {
                    if !cur_c {
                        return Transition::CannotRedefine;
                    }
                    Transition::Apply {
                        enumerable,
                        configurable,
                        kind: ResultKind::Accessor {
                            keep_get: false,
                            keep_set: false,
                        },
                    }
                }
                KindPatch::Data {
                    writable,
                    has_value,
                    same_value,
                } => {
                    if !cur_c && !cur_w && (writable == Some(true) || (has_value && !same_value)) {
                        return Transition::CannotRedefine;
                    }
                    let new_w = writable.unwrap_or(cur_w);
                    if enumerable == cur_e
                        && configurable == cur_c
                        && new_w == cur_w
                        && (!has_value || same_value)
                    {
                        Transition::NoOp
                    } else {
                        Transition::Apply {
                            enumerable,
                            configurable,
                            kind: ResultKind::Data {
                                writable: new_w,
                                keep_value: !has_value,
                            },
                        }
                    }
                }
            }
        }
        Current::Accessor {
            enumerable: cur_e,
            configurable: cur_c,
        } => {
            if !cur_c
                && (patch.configurable == Some(true)
                    || matches!(patch.enumerable, Some(e) if e != cur_e))
            {
                return Transition::CannotRedefine;
            }
            let enumerable = patch.enumerable.unwrap_or(cur_e);
            let configurable = patch.configurable.unwrap_or(cur_c);
            match patch.kind {
                KindPatch::Generic => {
                    if enumerable == cur_e && configurable == cur_c {
                        Transition::NoOp
                    } else {
                        Transition::Apply {
                            enumerable,
                            configurable,
                            kind: ResultKind::Accessor {
                                keep_get: true,
                                keep_set: true,
                            },
                        }
                    }
                }
                KindPatch::Data { writable, .. } => {
                    if !cur_c {
                        return Transition::CannotRedefine;
                    }
                    Transition::Apply {
                        enumerable,
                        configurable,
                        kind: ResultKind::Data {
                            writable: writable.unwrap_or(false),
                            keep_value: false,
                        },
                    }
                }
                KindPatch::Accessor {
                    has_get,
                    has_set,
                    same_get,
                    same_set,
                } => {
                    if !cur_c && ((has_get && !same_get) || (has_set && !same_set)) {
                        return Transition::CannotRedefine;
                    }
                    if enumerable == cur_e
                        && configurable == cur_c
                        && (!has_get || same_get)
                        && (!has_set || same_set)
                    {
                        Transition::NoOp
                    } else {
                        Transition::Apply {
                            enumerable,
                            configurable,
                            kind: ResultKind::Accessor {
                                keep_get: !has_get,
                                keep_set: !has_set,
                            },
                        }
                    }
                }
            }
        }
    }
}

/// Minimal state interface for ECMA-262 10.4.2.4 `ArraySetLength` (after `new_len` coercion).
pub(super) trait ArrayLengthTarget: ArrayLengthModel {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.state().len))]
    fn len(&self) -> u32;

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.state().writable))]
    fn length_writable(&self) -> bool;

    /// Attempt to delete own element `index`. Returns `false` if `index` is non-configurable.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => requires index < old(self).state().len, ensures deleted(old(self).state(), final(self).state(), index, ok)))]
    fn delete_element(&mut self, index: u32) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).state().writable, ensures final(self).state() == old(self).state().with_len(new_len)))]
    fn set_len(&mut self, new_len: u32);

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).state() == old(self).state().frozen()))]
    fn freeze_length(&mut self);
}

/// ECMA-262 10.4.2.4 `ArraySetLength` after `new_len` has already been coerced from `Desc.[[Value]]`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => requires length_patch_valid(new_len, patch), ensures set_length_result(old(target).state(), final(target).state(), new_len, patch, ok)))]
pub(super) fn array_set_length<T: ArrayLengthTarget>(
    target: &mut T,
    new_len: Option<u32>,
    patch: Patch,
) -> bool {
    let old_len = target.len();
    let old_writable = target.length_writable();
    let current = Current::Data {
        enumerable: false,
        configurable: false,
        writable: old_writable,
    };
    let checked_patch = match (new_len, patch.kind) {
        (Some(n), KindPatch::Data { writable, .. }) => Patch {
            kind: KindPatch::Data {
                writable,
                has_value: true,
                same_value: n == old_len,
            },
            ..patch
        },
        _ => patch,
    };
    let applied = validate_and_apply(true, current, checked_patch);
    let make_readonly = match applied {
        Transition::NotExtensible | Transition::CannotRedefine => return false,
        Transition::NoOp => return true,
        Transition::Apply {
            kind: ResultKind::Data { writable, .. },
            ..
        } => !writable,
        Transition::Apply {
            kind: ResultKind::Accessor { .. },
            ..
        } => return false,
    };
    let Some(new_len) = new_len else {
        if make_readonly {
            target.freeze_length();
        }
        return true;
    };
    if new_len >= old_len {
        if new_len != old_len {
            target.set_len(new_len);
        }
        if make_readonly {
            target.freeze_length();
        }
        return true;
    }
    let mut i = old_len;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant shrink_inv(old(target).state(), target.state(), new_len, i), decreases i))]
    while i > new_len {
        i -= 1;
        if !target.delete_element(i) {
            target.set_len(i + 1);
            if make_readonly {
                target.freeze_length();
            }
            return false;
        }
    }
    target.set_len(new_len);
    if make_readonly {
        target.freeze_length();
    }
    true
}
