verus! {
pub closed spec fn copies_with<V>(kind: ValueKind, view: Option<V>, action: CloneMethod<V>) -> bool {
    &&& action is Graph ==> kind.scalar() is None && view is None && !(kind is Array || kind is Record || kind is Date || kind is Regex)
    &&& match action {
        CloneMethod::Array => kind is Array,
        CloneMethod::Record => kind is Record || kind is Callable,
        CloneMethod::Date => kind is Date,
        CloneMethod::Regex => kind is Regex,
        CloneMethod::View(ops) => view == Some(ops) && !(kind is Array || kind is Record || kind is Callable),
        _ => true,
    }
}
}
