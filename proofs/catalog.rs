verus! {
pub closed spec fn copies_with(kind: ValueKind, action: CloneMethod) -> bool {
    match action {
        CloneMethod::Array => kind is Array,
        CloneMethod::Record => kind is Record,
        CloneMethod::Date => kind is Date,
        CloneMethod::Regex => kind is Regex,
        CloneMethod::View(element) => kind.element() == Some(element),
        CloneMethod::Retain => kind.scalar() is Some,
        CloneMethod::Graph => kind.scalar() is None && kind.element() is None && !(kind is Array || kind is Record || kind is Date || kind is Regex),
    }
}
}
