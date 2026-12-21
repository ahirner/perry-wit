verus! {
// --- Independent ECMA-262 10.1.6.3 ValidateAndApplyPropertyDescriptor model ---

pub(super) open spec fn is_data_patch(k: KindPatch) -> bool { k is Data }
pub(super) open spec fn is_accessor_patch(k: KindPatch) -> bool { k is Accessor }

pub(super) open spec fn compatible(cur: Current, patch: Patch) -> bool {
    match cur {
        Current::Absent => false,
        Current::Data { enumerable: e, configurable: c, writable: w } => {
            &&& c || patch.configurable != Some(true)
            &&& c || (patch.enumerable.is_none() || patch.enumerable == Some(e))
            &&& c || !is_accessor_patch(patch.kind)
            &&& match patch.kind {
                KindPatch::Data { writable, has_value, same_value } =>
                    c || w || (writable != Some(true) && (!has_value || same_value)),
                _ => true,
            }
        }
        Current::Accessor { enumerable: e, configurable: c } => {
            &&& c || patch.configurable != Some(true)
            &&& c || (patch.enumerable.is_none() || patch.enumerable == Some(e))
            &&& c || !is_data_patch(patch.kind)
            &&& match patch.kind {
                KindPatch::Accessor { has_get, has_set, same_get, same_set } =>
                    c || ((!has_get || same_get) && (!has_set || same_set)),
                _ => true,
            }
        }
    }
}

pub(super) open spec fn expected_apply(cur: Current, patch: Patch) -> (bool, bool, ResultKind) {
    match cur {
        Current::Absent => (
            patch.enumerable.unwrap_or(false),
            patch.configurable.unwrap_or(false),
            match patch.kind {
                KindPatch::Accessor { .. } => ResultKind::Accessor { keep_get: false, keep_set: false },
                KindPatch::Data { writable, .. } => ResultKind::Data { writable: writable.unwrap_or(false), keep_value: false },
                KindPatch::Generic => ResultKind::Data { writable: false, keep_value: false },
            },
        ),
        Current::Data { enumerable: e, configurable: c, writable: w } => (
            patch.enumerable.unwrap_or(e),
            patch.configurable.unwrap_or(c),
            match patch.kind {
                KindPatch::Generic => ResultKind::Data { writable: w, keep_value: true },
                KindPatch::Data { writable, has_value, .. } => ResultKind::Data { writable: writable.unwrap_or(w), keep_value: !has_value },
                KindPatch::Accessor { .. } => ResultKind::Accessor { keep_get: false, keep_set: false },
            },
        ),
        Current::Accessor { enumerable: e, configurable: c } => (
            patch.enumerable.unwrap_or(e),
            patch.configurable.unwrap_or(c),
            match patch.kind {
                KindPatch::Generic => ResultKind::Accessor { keep_get: true, keep_set: true },
                KindPatch::Data { writable, .. } => ResultKind::Data { writable: writable.unwrap_or(false), keep_value: false },
                KindPatch::Accessor { has_get, has_set, .. } => ResultKind::Accessor { keep_get: !has_get, keep_set: !has_set },
            },
        ),
    }
}

pub(super) open spec fn is_unchanged(cur: Current, patch: Patch) -> bool {
    match cur {
        Current::Absent => false,
        Current::Data { enumerable: e, configurable: c, writable: w } =>
            patch.enumerable.unwrap_or(e) == e && patch.configurable.unwrap_or(c) == c && match patch.kind {
                KindPatch::Generic => true,
                KindPatch::Data { writable, has_value, same_value } =>
                    writable.unwrap_or(w) == w && (!has_value || same_value),
                KindPatch::Accessor { .. } => false,
            },
        Current::Accessor { enumerable: e, configurable: c } =>
            patch.enumerable.unwrap_or(e) == e && patch.configurable.unwrap_or(c) == c && match patch.kind {
                KindPatch::Generic => true,
                KindPatch::Accessor { has_get, has_set, same_get, same_set } =>
                    (!has_get || same_get) && (!has_set || same_set),
                KindPatch::Data { .. } => false,
            },
    }
}

pub(super) open spec fn validates(extensible: bool, cur: Current, patch: Patch, out: Transition) -> bool {
    match cur {
        Current::Absent => if !extensible {
            out == Transition::NotExtensible
        } else {
            let (e, c, k) = expected_apply(cur, patch);
            out == Transition::Apply { enumerable: e, configurable: c, kind: k }
        },
        _ => if !compatible(cur, patch) {
            out == Transition::CannotRedefine
        } else if is_unchanged(cur, patch) {
            out == Transition::NoOp
        } else {
            let (e, c, k) = expected_apply(cur, patch);
            out == Transition::Apply { enumerable: e, configurable: c, kind: k }
        },
    }
}

// --- Independent ECMA-262 10.4.2.4 ArraySetLength model ---

pub(super) struct ArrayState {
    pub(super) len: u32,
    pub(super) writable: bool,
    pub(super) present: ISet<u32>,
    pub(super) pinned: ISet<u32>,
}

impl ArrayState {
    pub(super) open spec fn with_len(self, len: u32) -> Self { Self { len, ..self } }
    pub(super) open spec fn frozen(self) -> Self { Self { writable: false, ..self } }
    pub(super) open spec fn without(self, i: u32) -> Self { Self { present: self.present.remove(i), ..self } }
}

pub(super) trait ArrayLengthModel: Sized {
    spec fn state(&self) -> ArrayState;
}

pub(super) open spec fn deleted(a: ArrayState, b: ArrayState, index: u32, ok: bool) -> bool {
    &&& ok == !a.pinned.contains(index)
    &&& b == if ok { a.without(index) } else { a }
}

pub(super) open spec fn length_patch_valid(new_len: Option<u32>, patch: Patch) -> bool {
    new_len.is_some() ==> patch.kind matches KindPatch::Data { has_value: true, .. }
}

pub(super) open spec fn no_pinned_in(pinned: ISet<u32>, lo: u32, hi: u32) -> bool {
    forall |j: u32| lo <= j < hi ==> !#[trigger] pinned.contains(j)
}

pub(super) open spec fn removed_range(a: ISet<u32>, b: ISet<u32>, lo: u32, hi: u32) -> bool {
    forall |j: u32| #[trigger] b.contains(j) <==> (a.contains(j) && !(lo <= j < hi))
}

spec fn shrink_inv(a: ArrayState, cur: ArrayState, new_len: u32, i: u32) -> bool {
    &&& a.writable && cur.writable && cur.len == a.len && cur.pinned == a.pinned
    &&& new_len <= i <= a.len
    &&& no_pinned_in(a.pinned, i, a.len)
    &&& removed_range(a.present, cur.present, i, a.len)
}

pub(super) open spec fn set_length_result(
    a: ArrayState,
    b: ArrayState,
    new_len: Option<u32>,
    patch: Patch,
    ok: bool,
) -> bool {
    let cur = Current::Data { enumerable: false, configurable: false, writable: a.writable };
    let checked = match (new_len, patch.kind) {
        (Some(n), KindPatch::Data { writable, .. }) => Patch {
            kind: KindPatch::Data { writable, has_value: true, same_value: n == a.len },
            ..patch
        },
        _ => patch,
    };
    let want_writable = match patch.kind {
        KindPatch::Data { writable: Some(false), .. } => false,
        _ => a.writable,
    };
    if !compatible(cur, checked) {
        !ok && b == a
    } else {
        match new_len {
            None => ok && b == ArrayState { writable: want_writable, ..a },
            Some(n) if n >= a.len => ok && b == ArrayState { len: n, writable: want_writable, ..a },
            Some(n) => {
                &&& b.pinned == a.pinned
                &&& b.writable == want_writable
                &&& if no_pinned_in(a.pinned, n, a.len) {
                    ok && b.len == n && removed_range(a.present, b.present, n, a.len)
                } else {
                    !ok && exists |k: u32| n <= k < a.len && #[trigger] a.pinned.contains(k)
                        && no_pinned_in(a.pinned, (k + 1) as u32, a.len)
                        && b.len == k + 1
                        && removed_range(a.present, b.present, (k + 1) as u32, a.len)
                }
            }
        }
    }
}
}
