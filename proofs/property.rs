verus! {
use crate::{adapters::items, array_position, numeral};
broadcast use { crate::adapters::interned, crate::index::positions_are_unique, crate::subscriptions::ordering::facts_have_rows, Seq::<_>::lemma_take_len, Seq::<_>::lemma_take_succ_push, vstd::seq_lib::lemma_seq_contains_after_push };

/// What tells one member of an object from another. A collection holds its keys and its values in entries.
pub(crate) ghost enum Name { Text(Seq<u8>), Symbol(NameId), Entry(u32) }
/// The name is one of the first `n` items.
pub(crate) open spec fn item(k: Name, n: nat) -> bool { k matches Name::Text(s) && exists |i: u32| i < n && #[trigger] array_position(s, i) }
impl Property {
    pub(crate) open spec fn names(self, t: &TypeTable, k: Name) -> bool {
        match (self, k) {
            (Property::Entry(i), Name::Entry(j)) => i == j,
            (Property::Entry(_), _) | (_, Name::Entry(_)) => false,
            (Property::Any | Property::Argument(_), _) | (Property::Text, Name::Text(_)) | (Property::AnySymbol, Name::Symbol(_)) => true,
            (Property::Field(n), Name::Text(s)) => s == t.spelling(n),
            (Property::Item(i), Name::Text(s)) => array_position(s, i),
            (Property::Element, Name::Text(s)) => numeral(s) || item(k, u32::MAX as nat),
            (Property::Symbol(n), Name::Symbol(m)) => n == m,
            _ => false,
        }
    }
}

/// An object as a program can observe it.
pub(super) ghost struct Observed { own: spec_fn(Name) -> Option<Own>, inherited: spec_fn(Name) -> Option<Own>, level: nat, read: bool }
/// A plain member has the default attributes.
pub(super) ghost struct Own { value: int, plain: bool, code: bool }
spec fn special(o: Option<Own>) -> bool { o matches Some(o) && !o.plain }
spec fn code(o: Option<Own>) -> bool { o matches Some(o) && o.code }
impl Observed {
    spec fn at(self, k: Name) -> Option<Own> { (self.own)(k) }
    spec fn above(self, k: Name) -> Option<Own> { (self.inherited)(k) }
    spec fn reads(self, k: Name) -> Option<Own> { if self.at(k) is Some { self.at(k) } else { self.above(k) } }
    /// The edit can turn the object into `after`. Only an object that nothing has read yet can gain undeclared members.
    spec fn becomes(self, t: &TypeTable, edit: Edit, after: Self) -> bool {
        let (change, key) = edit;
        &&& after.read == self.read
        &&& change is Prototype || after.inherited == self.inherited
        &&& change is Integrity || after.level == self.level
        &&& change is Undeclared ==> !self.read
        &&& forall |k: Name| #![trigger after.at(k)] after.at(k) == self.at(k) || match change {
            Change::Value => key.names(t, k) && after.at(k) is Some && special(after.at(k)) == special(self.at(k)) && code(after.at(k)) == code(self.at(k)),
            Change::Absent => key.names(t, k) && after.at(k) is None,
            Change::Descriptor => key.names(t, k) && after.at(k) is Some && (code(after.at(k)) ==> code(self.at(k))),
            Change::Accessor => key.names(t, k) && after.at(k) is Some,
            Change::Undeclared => self.at(k) is None && k is Text && after.at(k) is Some && !special(after.at(k)) && !code(after.at(k)),
            _ => false,
        }
    }
    /// The answer for `after` can differ from the one for the object.
    spec fn tells(self, t: &TypeTable, probe: Probe, after: Self) -> bool {
        exists |k: Name| #![trigger after.at(k)] #![trigger after.above(k)] match probe {
            Probe::Member(q) => q.names(t, k) && self.reads(k) is None && after.reads(k) is Some,
            Probe::Overwritten(q) => q.names(t, k) && self.read && after.reads(k) != self.reads(k),
            Probe::Prototype => after.above(k) != self.above(k),
            Probe::Holes => item(k, u32::MAX as nat) && self.at(k) is Some && after.at(k) is None,
            Probe::Descriptor(q) => q.names(t, k) && special(after.at(k)) && !special(self.at(k)),
            Probe::Accessor(q) => q.names(t, k) && (code(after.at(k)) && !code(self.at(k)) || code(after.above(k)) && !code(self.above(k))),
        }
    }
    /// The object is a list of `n` plain items.
    spec fn tuple(self, n: nat) -> bool { forall |k: Name| !(k is Entry) ==> !special(#[trigger] self.at(k)) && (self.at(k) is Some <==> item(k, n)) }
    /// The object is plain members under texts.
    spec fn dictionary(self) -> bool { self.level == 0 && forall |k: Name| !special(#[trigger] self.at(k)) && (k is Symbol ==> self.at(k) is None) }
}
/// The edit can change the answer.
pub(super) closed spec fn decides(t: &TypeTable, probe: Probe, edit: Edit) -> bool { exists |a: Observed, b: Observed| #![trigger a.becomes(t, edit, b)] #![trigger a.tells(t, probe, b)] a.becomes(t, edit, b) && a.tells(t, probe, b) }

impl Needs {
    /// Storage that meets the needs still describes the object after the edit. Parsed lists have no undeclared members.
    pub(super) closed spec fn suffices(self, t: &TypeTable, edit: Edit) -> bool {
        forall |a: Observed, b: Observed| #[trigger] a.becomes(t, edit, b) ==>
            (forall |n: nat| self.length <= n < u32::MAX && #[trigger] a.tuple(n) && !(edit.0 is Undeclared) ==> b.tuple(n)) && (a.dictionary() && !self.properties ==> b.dictionary() && b.inherited == a.inherited)
    }
    pub(super) closed spec fn within(self, more: Self) -> bool { self.length <= more.length && (self.properties ==> more.properties) }
    pub(super) closed spec fn met(self, layout: Layout) -> bool {
        match layout { Layout::Tuple(slots) => items(slots).len() >= self.length, Layout::Dictionary(item) => self.properties ==> item == Ty::DYNAMIC, _ => true }
    }
}

/// An object that a question can concern: the edits that name it, and whether dynamic code can hold it.
pub(super) ghost struct Subject { own: Set<Edit>, held: bool }
impl Subject {
    spec fn changed_by(self, x: (Reach, Edit)) -> bool { match x.0 { Reach::Named => self.own.contains(x.1), Reach::Dynamic => self.held } }
    /// Dynamic edits are asked for once the edits that name the object left the question open.
    spec fn asked(self, t: &TypeTable, reach: Reach, probe: Probe) -> bool { reach is Dynamic ==> forall |edit: Edit| self.own.contains(edit) ==> !#[trigger] decides(t, probe, edit) }
}
pub(super) closed spec fn hits(t: &TypeTable, reach: Reach, probe: Probe, x: (Reach, Edit)) -> bool { decides(t, probe, x.1) && exists |s: Subject| #[trigger] s.changed_by(x) && s.asked(t, reach, probe) }
impl Edits {
    spec fn row(self, name: Option<NameId>) -> Seq<(Reach, Edit)> {
        let n = Fact::Property(name).key().1;
        if n < self.0@.len() { self.0@[n as int]@ } else { seq![] }
    }
    pub(super) closed spec fn holds(self, x: (Reach, Edit)) -> bool { self.row(x.1.1.bucket()).contains(x) }
    pub(super) closed spec fn valid(self) -> bool { forall |n: int, i: int| 0 <= n < self.0@.len() && 0 <= i < self.0@[n]@.len() ==> filed((#[trigger] self.0@[n]@[i]).1) == self.0@[n]@[i].1 && Fact::Property(self.0@[n]@[i].1.1.bucket()).key().1 == n }
    pub(super) closed spec fn recorded(self, z: Self, reach: Reach, edit: Edit, s: Subscriptions, u: Subscriptions, a: Set<InstanceId>, b: Set<InstanceId>) -> bool {
        let new = (reach, filed(edit));
        &&& z.valid() && u.ready() && forall |x: (Reach, Edit)| #[trigger] z.holds(x) == (self.holds(x) || x == new)
        &&& forall |r: InstanceId| #![trigger b.contains(r)] a.contains(r) || !self.holds(new) && (s.reads(r, Fact::Property(new.1.1.bucket())) || s.reads(r, Fact::Published)) ==> b.contains(r)
    }
    /// The answer covers every edit so far, and the reader runs again after any other edit that could change it.
    pub(super) closed spec fn answered(self, t: &TypeTable, reach: Reach, probe: Probe, s: Subscriptions, u: Subscriptions, r: InstanceId, out: bool) -> bool {
        &&& u.ready() && forall |q: InstanceId, f: Fact| s.reads(q, f) ==> #[trigger] u.reads(q, f)
        &&& !out ==> forall |x: (Reach, Edit)| #[trigger] self.holds(x) ==> !hits(t, reach, probe, x)
        &&& !out ==> forall |edit: Edit| #[trigger] decides(t, probe, edit) ==> u.reads(r, Fact::Property(filed(edit).1.bucket())) || u.reads(r, Fact::Published)
    }
}
}
