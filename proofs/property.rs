verus! {
broadcast use crate::adapters::interned;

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
spec fn representative(t:&TypeTable,p:Property)->Name {
    match p {
        Property::Field(n)=>Name::Text(t.spelling(n)),
        Property::Symbol(n)=>Name::Symbol(n),
        _=>Name::Symbol(NameId(0)),
    }
}

pub(super) open spec fn sees(t: &TypeTable, query: Selector, stored: Selector) -> bool {
    use Selector::*;
    match (stored, query) {
        (_, Has(q)) => match stored {Prototype=>true, Member(Part::Restricted,_)=>false, Member(_,k)|Absent(k)=>overlap(t,k,q),_=>false},
        (_, Holes) => stored matches Absent(k) && overlap(t, k, Property::Element),
        (Member(Part::Redefined,k),Member(Part::Data,q)) |
        (Member(Part::Descriptor,k),Member(Part::Data | Part::Getter | Part::Setter,q)) => overlap(t,k,q),
        (Member(x, k), Member(y, q)) => x == y && overlap(t, k, q),
        (Absent(k), Member(Part::Data,q)) => overlap(t,k,q),
        (Member(Part::Data, Property::Field(n)), Absent(k)) => overlap(t, k, Property::Field(n)),
        _ => stored == query,
    }
}
}
