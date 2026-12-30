//! The properties of objects, the edits that change them and the questions that edits answer.
use super::{
    InstanceId,
    events::Fact,
    subscriptions::{Subscriptions, Worklist},
};
use crate::engine::types::{Layout, NameId, Ty, TyKind, TypeTable, materialize};
use perry_hir::ir::Expr;
use pliron::context::Context;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
pub(super) enum Change {
    Value,
    /// A deletion, or a hole in an array.
    Absent,
    /// An accessor or attributes, which no typed layout can represent.
    Descriptor,
    Prototype,
    Integrity,
    /// Parsed data can hold members that its type does not declare.
    Undeclared,
}

pub(super) type Edit = (Change, Property);

/// A question about an object that an edit can answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Probe {
    /// Whether the object can have a property that its layout does not show.
    Member(Property),
    /// Whether a guarded read of the property can differ from the test.
    Overwritten(Property),
    Prototype,
    Holes,
    Descriptor(Property),
}

impl Probe {
    fn key(self) -> Property {
        match self {
            Self::Member(key) | Self::Overwritten(key) | Self::Descriptor(key) => key,
            Self::Prototype => Property::Any,
            Self::Holes => Property::Element,
        }
    }

    pub(super) fn answered_by(self, (change, key): Edit, types: &TypeTable) -> bool {
        match (self, change) {
            (Self::Member(_) | Self::Overwritten(_) | Self::Prototype, Change::Prototype)
            | (Self::Member(_), Change::Undeclared) => true,
            (Self::Member(asked), Change::Value | Change::Descriptor)
            | (Self::Overwritten(asked), Change::Value | Change::Descriptor | Change::Absent)
            | (Self::Descriptor(asked), Change::Descriptor) => key.overlaps(asked, types),
            (Self::Holes, Change::Absent) => key.overlaps(Property::Element, types),
            _ => false,
        }
    }
}

/// The objects that a published edit can have changed, from the fewest questions to the most.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Reach {
    /// Objects that a type or their creation names.
    Named,
    /// Every object that dynamic code can hold.
    Dynamic,
}

/// The edits of the program by the name of their key.
#[derive(Default)]
pub(super) struct Edits(Vec<Vec<(Reach, Edit)>>);

impl Edits {
    pub(super) fn record(
        &mut self,
        reach: Reach,
        (change, key): Edit,
        subs: &mut Subscriptions,
        jobs: &mut Worklist,
    ) {
        let key = key.unresolved();
        let target = Fact::Property(key.bucket());
        let row = materialize(&mut self.0, target.key().1, Vec::new);
        let entry = (reach, (change, key));
        if !row.contains(&entry) {
            row.push(entry);
            subs.announce(jobs, target);
            subs.announce(jobs, Fact::Published);
        }
    }

    /// Whether an edit of at least `reach` answers the question.
    pub(super) fn answer(
        &self,
        types: &TypeTable,
        reach: Reach,
        probe: Probe,
        subs: &mut Subscriptions,
        reader: InstanceId,
    ) -> bool {
        let key = probe.key();
        if key.bucket().is_none() && matches!(probe, Probe::Member(_) | Probe::Overwritten(_)) {
            return true;
        }
        let mut answered = false;
        for name in [None, key.bucket()] {
            subs.read(reader, Fact::Property(name));
            answered = answered || self.touches(types, reach, probe, name);
        }
        answered
    }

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

    fn touches(&self, types: &TypeTable, reach: Reach, probe: Probe, name: Option<NameId>) -> bool {
        let Some(row) = self.0.get(Fact::Property(name).key().1) else {
            return false;
        };
        for &(reached, edit) in row {
            if reached >= reach && probe.answered_by(edit, types) {
                return true;
            }
        }
        false
    }
}

impl Property {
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
                matches!(perry_mir::array_index(types.bytes(name)), Some(i) if i == position)
            }
            (Field(name), Element) | (Element, Field(name)) => types.numeric(name),
            _ => self == other,
        }
    }

    /// The least length of a list of which this key names only items.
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

    fn names_item(self, types: &TypeTable) -> bool {
        match self {
            Self::Field(name) => perry_mir::array_index(types.bytes(name)).is_some(),
            Self::Symbol(_) | Self::AnySymbol | Self::Entry(_) => false,
            _ => true,
        }
    }
}

impl Property {
    pub(in crate::engine) fn symbol(types: &mut TypeTable, expr: &Expr) -> Self {
        match expr.known_symbol() {
            Some(name) => Property::Symbol(types.intern_name(&name)),
            None => Property::AnySymbol,
        }
    }

    pub(super) fn unresolved(self) -> Self {
        match self {
            Self::Argument(_) => Self::Any,
            _ => self,
        }
    }

    /// The property that a computed key of type `ty` names.
    pub(super) fn computed(types: &mut TypeTable, ctx: &Context, ty: Ty) -> Option<Self> {
        match types.kind(ty) {
            TyKind::Bottom => None,
            TyKind::Literal(name) => Some(Self::Field(types.intern_symbol(ctx, name))),
            TyKind::Symbol => Some(Self::AnySymbol),
            TyKind::Number | TyKind::Int32 | TyKind::NumberLiteral(_) => Some(Self::Element),
            _ if types.converts_to_text(ty) => Some(Self::Text),
            _ => Some(Self::Any),
        }
    }
}

impl Needs {
    /// What the storage of an object needs after an edit.
    pub(super) fn of((change, key): Edit, types: &TypeTable) -> Self {
        let length = match change {
            Change::Value => key.extent(types),
            Change::Absent if !key.names_item(types) => 0,
            Change::Absent | Change::Descriptor | Change::Prototype => u32::MAX,
            Change::Integrity | Change::Undeclared => 0,
        };
        let properties = match change {
            Change::Value => key.overlaps(Property::AnySymbol, types),
            Change::Absent | Change::Undeclared => false,
            Change::Descriptor | Change::Prototype | Change::Integrity => true,
        };
        Self { length, properties }
    }

    /// What the storage of an object needs after dynamic code edits it.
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
