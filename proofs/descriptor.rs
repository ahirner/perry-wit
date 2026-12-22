verus! {
// Only an existing field of the same kind can supply an omitted value.
pub(super) open spec fn patched_kind(cur: Current, patch: KindPatch<bool>) -> ResultKind {
    match (cur, patch) {
        (Current::Data { writable, .. }, KindPatch::Generic) =>
            ResultKind::Data { writable, keep_value: true },
        (Current::Accessor { .. }, KindPatch::Generic) =>
            ResultKind::Accessor { keep_get: true, keep_set: true },
        (Current::Data { writable: w, .. }, KindPatch::Data { writable, value }) =>
            ResultKind::Data { writable: writable.unwrap_or(w), keep_value: value.is_none() },
        (Current::Accessor { .. }, KindPatch::Accessor { same_get, same_set }) =>
            ResultKind::Accessor { keep_get: same_get.is_none(), keep_set: same_set.is_none() },
        (_, KindPatch::Accessor { .. }) => ResultKind::Accessor { keep_get: false, keep_set: false },
        (_, KindPatch::Data { writable, .. }) =>
            ResultKind::Data { writable: writable.unwrap_or(false), keep_value: false },
        (_, KindPatch::Generic) => ResultKind::Data { writable: false, keep_value: false },
    }
}

// A fixed property permits edits to a writable data field. Every other
// supplied field must already agree with the stored descriptor.
pub(super) open spec fn validates(extensible: bool, cur: Current, patch: Patch, out: Transition) -> bool {
    let (e, c) = match cur {
        Current::Data { enumerable, configurable, .. }
        | Current::Accessor { enumerable, configurable } => (enumerable, configurable),
        Current::Absent => (false, false),
    };
    let enumerable = patch.enumerable.unwrap_or(e);
    let configurable = patch.configurable.unwrap_or(c);
    let flags_equal = enumerable == e && configurable == c;
    let (allowed, equal) = match (cur, patch.kind) {
        (_, KindPatch::Generic) => (true, true),
        (Current::Data { writable: w, .. }, KindPatch::Data { writable, value }) => {
            let unchanged = writable.unwrap_or(w) == w && value != Some(false);
            (w || unchanged, unchanged)
        }
        (Current::Accessor { .. }, KindPatch::Accessor { same_get, same_set }) => {
            let unchanged = same_get != Some(false) && same_set != Some(false);
            (unchanged, unchanged)
        }
        _ => (false, false),
    };
    out == if cur is Absent && !extensible {
        Transition::NotExtensible
    } else if !(cur is Absent) && !c && !(flags_equal && allowed) {
        Transition::CannotRedefine
    } else if !(cur is Absent) && flags_equal && equal {
        Transition::NoOp
    } else {
        Transition::Apply { enumerable, configurable, kind: patched_kind(cur, patch.kind) }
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
    spec fn dense(&self) -> u32;
}

pub(super) open spec fn deleted(a: ArrayState, b: ArrayState, index: u32, ok: bool) -> bool {
    &&& ok == !a.pinned.contains(index)
    &&& b == if ok { a.without(index) } else { a }
}

pub(super) open spec fn empty_range(indices: ISet<u32>, lo: u32, hi: u32) -> bool {
    forall |j: u32| lo <= j < hi ==> !#[trigger] indices.contains(j)
}

pub(super) open spec fn removed_range(a: ISet<u32>, b: ISet<u32>, lo: u32, hi: u32) -> bool {
    forall |j: u32| #[trigger] b.contains(j) <==> (a.contains(j) && !(lo <= j < hi))
}

spec fn shrink_inv(a: ArrayState, cur: ArrayState, new_len: u32, i: u32) -> bool {
    &&& a.writable && cur.writable && cur.len == a.len && cur.pinned == a.pinned
    &&& new_len <= i <= a.len
    &&& empty_range(a.pinned, i, a.len)
    &&& removed_range(a.present, cur.present, i, a.len)
}

pub(super) open spec fn set_length_result(
    a: ArrayState,
    b: ArrayState,
    patch: Patch<u32>,
    ok: bool,
) -> bool {
    let (new_len, want_writable) = match patch.kind {
        KindPatch::Data { value, writable } => (value, writable.unwrap_or(a.writable)),
        _ => (None, a.writable),
    };
    if patch.kind is Accessor || patch.configurable == Some(true) || patch.enumerable == Some(true)
        || (!a.writable && (want_writable || new_len.unwrap_or(a.len) != a.len)) {
        !ok && b == a
    } else {
        match new_len {
            None => ok && b == ArrayState { writable: want_writable, ..a },
            Some(n) if n >= a.len => ok && b == ArrayState { len: n, writable: want_writable, ..a },
            Some(n) => {
                &&& b.pinned == a.pinned
                &&& b.writable == want_writable
                &&& if empty_range(a.pinned, n, a.len) {
                    ok && b.len == n && removed_range(a.present, b.present, n, a.len)
                } else {
                    !ok && exists |k: u32| n <= k < a.len && #[trigger] a.pinned.contains(k)
                        && empty_range(a.pinned, (k + 1) as u32, a.len)
                        && b.len == k + 1
                        && removed_range(a.present, b.present, (k + 1) as u32, a.len)
                }
            }
        }
    }
}
}
