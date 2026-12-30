use super::{
    InstanceId,
    events::Fact,
    subscriptions::{Subscriptions, Worklist},
};
use crate::engine::types::{Layout, NameId, Ty, TypeTable, materialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(in crate::engine) enum Property {
    Field(NameId),
    Argument(u32),
    Symbol(NameId),
    AnySymbol,
    Item(u32),
    Element,
    /// Any property but those under a symbol.
    Text,
    Any,
    /// The keys or the values of a collection, which no property names.
    Entry(u32),
}

/// How a write changes an object under a key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Change {
    Value,
    /// A deletion, or a hole in an array.
    Absent,
    /// A value with attributes, which no typed layout can represent.
    Descriptor,
    /// A definition that can be an accessor.
    Accessor,
    Prototype,
    Integrity,
    /// Parsed data can hold members that its type does not declare.
    Undeclared,
}

pub(super) type Edit = (Change, Property);

/// The edit under a key that no caller chooses. Some changes concern the whole object.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(ensures forall |t: &TypeTable, probe: Probe| #[trigger] decides(t, probe, edit) ==> decides(t, probe, filed(edit)), returns filed(edit)))]
pub(super) fn filed(edit: Edit) -> Edit {
    match edit {
        (_, Property::Argument(_))
        | (Change::Prototype | Change::Integrity | Change::Undeclared, _) => {
            (edit.0, Property::Any)
        }
        _ => edit,
    }
}

/// A question about an object that an edit can answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Probe {
    /// Whether the object can have a property that its layout does not show.
    Member(Property),
    /// Whether a guarded read of the property can differ from the test.
    Overwritten(Property),
    Prototype,
    Holes,
    /// Whether the object itself can have attributes or an accessor under the property.
    Descriptor(Property),
    /// Whether a read of the property can run code.
    Accessor(Property),
}

impl Probe {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(returns self.key()))]
    fn key(self) -> Property {
        match self {
            Self::Member(key)
            | Self::Overwritten(key)
            | Self::Descriptor(key)
            | Self::Accessor(key) => key,
            Self::Prototype => Property::Any,
            Self::Holes => Property::Element,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures decides(types, self, edit) ==> out))]
    pub(super) fn answered_by(self, edit: Edit, types: &TypeTable) -> bool {
        let (change, key) = edit;
        match (self, change) {
            (
                Self::Member(_) | Self::Overwritten(_) | Self::Accessor(_) | Self::Prototype,
                Change::Prototype,
            )
            | (Self::Member(_), Change::Undeclared) => true,
            (Self::Member(asked), Change::Value | Change::Descriptor | Change::Accessor)
            | (
                Self::Overwritten(asked),
                Change::Value | Change::Descriptor | Change::Accessor | Change::Absent,
            )
            | (Self::Descriptor(asked), Change::Descriptor | Change::Accessor)
            | (Self::Accessor(asked), Change::Accessor) => key.overlaps(asked, types),
            (Self::Holes, Change::Absent) => key.overlaps(Property::Element, types),
            _ => false,
        }
    }
}

/// The objects that a published edit can have changed, from the fewest questions to the most.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Reach {
    /// Objects that a type or their creation names.
    Named,
    /// Every object that dynamic code can hold.
    Dynamic,
}

impl Reach {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns asked is Named || self is Dynamic))]
    fn includes(self, asked: Self) -> bool {
        matches!(asked, Self::Named) || matches!(self, Self::Dynamic)
    }
}

/// The edits of the program by the name of their key.
#[derive(Default)]
pub(super) struct Edits(Vec<Vec<(Reach, Edit)>>);

#[cfg_attr(verus_keep_ghost, verus_spec(row => ensures row@ == Seq::<(Reach, Edit)>::empty()))]
fn no_edits() -> Vec<(Reach, Edit)> {
    Vec::new()
}

impl Edits {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).valid(), old(subs).ready(), ensures old(self).recorded(*final(self), reach, edit, *old(subs), *final(subs), old(jobs)@, final(jobs)@)))]
    pub(super) fn record(
        &mut self,
        reach: Reach,
        edit: Edit,
        subs: &mut Subscriptions,
        jobs: &mut Worklist,
    ) {
        let edit = filed(edit);
        let target = Fact::Property(edit.1.bucket());
        let row = materialize(&mut self.0, target.key().1, no_edits);
        let entry = (reach, edit);
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant !row@.take(it.index@).contains(entry)))]
        for &known in row.iter() {
            if known == entry {
                return;
            }
        }
        row.push(entry);
        subs.announce(jobs, target);
        subs.announce(jobs, Fact::Published);
    }

    /// Whether an edit of at least `reach` answers the question.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), old(subs).ready(), ensures self.answered(types, reach, probe, *old(subs), *final(subs), reader, out)))]
    pub(super) fn answer(
        &self,
        types: &TypeTable,
        reach: Reach,
        probe: Probe,
        subs: &mut Subscriptions,
        reader: InstanceId,
    ) -> bool {
        let Some(name) = probe.key().bucket() else {
            subs.read(reader, Fact::Published);
            #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |n: int, i: int| 0 <= n < it.index@ && 0 <= i < self.0@[n]@.len() ==> !hits(types, reach, probe, #[trigger] self.0@[n]@[i])))]
            for row in &self.0 {
                if touches(row, types, reach, probe) {
                    return true;
                }
            }
            return false;
        };
        subs.read(reader, Fact::Property(None));
        subs.read(reader, Fact::Property(Some(name)));
        self.touches(types, reach, probe, None) || self.touches(types, reach, probe, Some(name))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> forall |i: int| 0 <= i < self.row(name).len() ==> !hits(types, reach, probe, #[trigger] self.row(name)[i])))]
    fn touches(&self, types: &TypeTable, reach: Reach, probe: Probe, name: Option<NameId>) -> bool {
        let row = Fact::Property(name).key().1;
        row < self.0.len() && touches(&self.0[row], types, reach, probe)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> forall |i: int| 0 <= i < row@.len() ==> !hits(types, reach, probe, #[trigger] row@[i])))]
fn touches(row: &[(Reach, Edit)], types: &TypeTable, reach: Reach, probe: Probe) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |i: int| 0 <= i < it.index@ ==> !hits(types, reach, probe, #[trigger] row@[i])))]
    for &(reached, edit) in row {
        if reached.includes(reach) && probe.answered_by(edit, types) {
            return true;
        }
    }
    false
}

#[cfg(not(verus_keep_ghost))]
impl Edits {
    /// Whether every edit that dynamic code published satisfies `test`.
    pub(super) fn all(
        &self,
        subs: &mut Subscriptions,
        reader: InstanceId,
        test: impl Fn(Edit) -> bool,
    ) -> bool {
        subs.read(reader, Fact::Published);
        (self.0.iter().flatten())
            .filter(|(reach, _)| *reach == Reach::Dynamic)
            .all(|&(_, edit)| test(edit))
    }
}

impl Property {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.bucket()))]
    pub(super) fn bucket(self) -> Option<NameId> {
        match self {
            Self::Field(id) | Self::Symbol(id) => Some(id),
            _ => None,
        }
    }

    pub(super) fn names_element(self) -> bool {
        matches!(self, Self::Item(_) | Self::Element)
    }

    /// Whether every list has the property, where `length` is the key of its length.
    pub(super) fn is_of_list(self, length: Self) -> bool {
        self.names_element() || self == length
    }

    pub(super) fn item(i: usize) -> Self {
        if i < u32::MAX as usize {
            Self::Item(i as u32)
        } else {
            Self::Any
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |k: Name| #[trigger] self.names(types, k) && other.names(types, k) ==> out))]
    pub(super) fn overlaps(self, other: Self, types: &TypeTable) -> bool {
        use Property::*;
        match (self, other) {
            (Entry(slot), Entry(other)) => slot == other,
            (Entry(_), _) | (_, Entry(_)) => false,
            (Any, _)
            | (_, Any)
            | (Argument(_), _)
            | (_, Argument(_))
            | (AnySymbol, Symbol(_))
            | (Symbol(_), AnySymbol)
            | (Item(_), Element)
            | (Element, Item(_))
            | (Field(_) | Item(_) | Element, Text)
            | (Text, Field(_) | Item(_) | Element) => true,
            (Field(name), Item(position)) | (Item(position), Field(name)) => {
                match perry_mir::array_index(types.bytes(name)) {
                    Some(i) => i == position,
                    None => false,
                }
            }
            (Field(name), Element) | (Element, Field(name)) => {
                perry_mir::array_index(types.bytes(name)).is_some() || types.numeric(name)
            }
            _ => self == other,
        }
    }

    /// The least length of a list of which this key names only items.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |k: Name| #[trigger] self.names(types, k) && !(k is Entry) ==> item(k, out as nat) || out == u32::MAX))]
    fn extent(self, types: &TypeTable) -> u32 {
        let position = match self {
            Self::Field(name) => perry_mir::array_index(types.bytes(name)),
            Self::Item(position) => Some(position),
            Self::Entry(_) => return 0,
            _ => None,
        };
        match position {
            Some(position) => position.saturating_add(1),
            None => u32::MAX,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures !out ==> forall |k: Name, n: nat| #[trigger] self.names(types, k) ==> !#[trigger] item(k, n)))]
    fn names_item(self, types: &TypeTable) -> bool {
        match self {
            Self::Field(name) => perry_mir::array_index(types.bytes(name)).is_some(),
            Self::Symbol(_) | Self::AnySymbol | Self::Entry(_) => false,
            _ => true,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Needs {
    /// What the storage of an object needs after an edit.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.suffices(types, edit)))]
    pub(super) fn of(edit: Edit, types: &TypeTable) -> Self {
        let (change, key) = edit;
        let length = match change {
            Change::Value => key.extent(types),
            Change::Absent if !key.names_item(types) => 0,
            Change::Absent | Change::Descriptor | Change::Accessor | Change::Prototype => u32::MAX,
            Change::Integrity | Change::Undeclared => 0,
        };
        let properties = match change {
            Change::Value => key.overlaps(Property::AnySymbol, types),
            Change::Absent | Change::Undeclared => false,
            Change::Descriptor | Change::Accessor | Change::Prototype | Change::Integrity => true,
        };
        Self { length, properties }
    }

    /// What the storage of an object needs after dynamic code edits it.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.suffices(types, edit)))]
    pub(super) fn of_dynamic(edit: Edit, types: &TypeTable) -> Self {
        let needs = Self::of(edit, types);
        match edit.0 {
            Change::Value => needs.join(Self::of_list()),
            _ => needs,
        }
    }
}

/// What the storage of an object needs after a write.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Needs {
    /// The least length of a list that the write neither resizes nor leaves with a hole.
    length: u32,
    /// Attributes, accessors, symbol keys, a prototype or an integrity level.
    properties: bool,
}

impl Needs {
    pub(super) fn of_list() -> Self {
        Self {
            length: u32::MAX,
            properties: false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures self.within(out), other.within(out)))]
    pub(super) fn join(self, other: Self) -> Self {
        let length = if self.length < other.length {
            other.length
        } else {
            self.length
        };
        Self {
            length,
            properties: self.properties || other.properties,
        }
    }

    /// The layout that an object with `layout` has to take.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.is_none() ==> self.met(layout), out matches Some(next) ==> !self.met(layout) && self.met(next)))]
    pub(super) fn reshaped(self, types: &TypeTable, layout: Layout) -> Option<Layout> {
        match layout {
            Layout::Tuple(slots) if types.ty_slice(slots).len() < self.length as usize => {
                Some(Layout::Array(Ty::NEVER))
            }
            Layout::Dictionary(item) if self.properties && item != Ty::DYNAMIC => {
                Some(Layout::Dictionary(Ty::DYNAMIC))
            }
            _ => None,
        }
    }
}

/// An array spread stands for any number of arguments. Only the prefix has fixed positions.
pub(super) fn supplied<T>(args: &[T], spread: Option<usize>) -> (&[T], Option<usize>) {
    match spread {
        Some(i) => (&args[..i.min(args.len())], None),
        None => (args, Some(args.len())),
    }
}
