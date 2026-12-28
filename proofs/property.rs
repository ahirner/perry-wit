verus! {
broadcast use { naming::shared_name, crate::adapters::interned, vstd::seq_lib::lemma_seq_contains_after_push, Seq::<_>::lemma_take_any_succ, crate::law::any_here, Seq::<_>::lemma_take_len };

mod naming {
use super::*;
pub(crate) enum Name { Text(Seq<u8>), Symbol(NameId) }

impl Property {
    pub(crate) open spec fn names(self, t: &TypeTable, k: Name) -> bool {
        match (self, k) {
            (Property::Any | Property::Argument(_), _) => true,
            (Property::Field(n), Name::Text(s)) => s == t.spelling(n),
            (Property::Item(i), Name::Text(s)) => crate::array_position(s) == Some(i),
            (Property::Element, Name::Text(s)) => crate::numeral(s),
            (Property::Index, Name::Text(_)) => true,
            (Property::Symbol(n), Name::Symbol(m)) => n == m,
            (Property::AnySymbol, Name::Symbol(_)) => true,
            _ => false,
        }
    }
    pub(crate) open spec fn positions(self) -> bool {
        self is Any || self is Argument || self is Item || self is Element || self is Index
    }
}
pub(crate) open spec fn canonical(k: Property) -> Property { if k is Argument { Property::Any } else { k } }
pub(crate) open spec fn meets(t: &TypeTable, a: Property, b: Property) -> bool {
    exists |k: Name| #[trigger] a.names(t, k) && b.names(t, k)
}
pub(crate) open spec fn overlap(t: &TypeTable, a: Property, b: Property) -> bool {
    meets(t, a, b) || (a.positions() && b.positions() && !(a is Item && b is Item && a != b))
}
    pub(crate) broadcast proof fn shared_name(t: &TypeTable, a: Property, b: Property)
        ensures
            a matches Property::Field(n) && b.names(t, Name::Text(t.spelling(n))) ==> #[trigger] meets(t, a, b),
            b matches Property::Field(n) && a.names(t, Name::Text(t.spelling(n))) ==> meets(t, a, b),
            a matches Property::Symbol(n) && b.names(t, Name::Symbol(n)) ==> meets(t, a, b),
            b matches Property::Symbol(n) && a.names(t, Name::Symbol(n)) ==> meets(t, a, b),
            a.names(t, Name::Symbol(NameId(0))) && b.names(t, Name::Symbol(NameId(0))) ==> meets(t, a, b),
    {
        if let Property::Field(n) = a { assert(a.names(t, Name::Text(t.spelling(n)))); }
        if let Property::Symbol(n) = a { assert(a.names(t, Name::Symbol(n))); }
    }
}
pub(crate) use naming::{Name, canonical, overlap};

pub(super) open spec fn sees(t: &TypeTable, query: Selector, stored: Selector) -> bool {
    use Selector::*;
    match (stored, query) {
        (_, Has(q)) => stored is Prototype || (stored matches Member(_, k) && overlap(t, k, q)),
        (_, Holes) => stored matches Absent(k) && overlap(t, k, Property::Element),
        (Reentry | Member(..), Enumerated(..)) | (Reentry, Member(Part::Data, _) | Own(Part::Data, _)) => true,
        (Member(x, k), Member(y, q) | Own(y, q)) => x == y && overlap(t, k, q),
        (Absent(k), Member(Part::Data, Property::Field(n))) | (Member(Part::Data, Property::Field(n)), Absent(k)) => overlap(t, k, Property::Field(n)),
        _ => stored == query,
    }
}
}
