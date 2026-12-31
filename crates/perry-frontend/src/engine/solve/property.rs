use super::{
    InstanceId,
    events::Fact,
    subscriptions::{Subscriptions, Worklist},
};
use crate::engine::types::{Layout, NameId, Ty, TypeTable, materialize};

pub(super) use crate::engine::types::Property;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Change {
    Value,
    Absent,
    Descriptor,
    Accessor,
    Prototype,
    Integrity,
    Undeclared,
}

pub(super) type Edit = (Change, Property);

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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Probe {
    Member(Property),
    Overwritten(Property),
    Prototype,
    Holes,
    Descriptor(Property),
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        decides(types, self, edit) ==> out,
        self.precise(edit, out)))]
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
            (Self::Holes, Change::Value) => matches!(key, Property::Item(n) if n > 0),
            (Self::Holes, Change::Absent) => key.overlaps(Property::Element, types),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) enum Reach {
    Named,
    Dynamic,
}

#[derive(Default)]
pub(super) struct Edits(Vec<Vec<(Reach, Edit)>>);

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
        let row = materialize(&mut self.0, target.key().1, Vec::new);
        let entry = (reach, edit);
        if row.contains(&entry) {
            return;
        }
        row.push(entry);
        subs.announce(jobs, target);
        subs.announce(jobs, Fact::Published);
    }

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
        let reachable = matches!(reach, Reach::Named) || matches!(reached, Reach::Dynamic);
        if reachable && probe.answered_by(edit, types) {
            return true;
        }
    }
    false
}

#[cfg(not(verus_keep_ghost))]
impl Edits {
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

    pub(super) fn is_of_list(self, length: Self) -> bool {
        self.names_element() || self == length
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out == if i < u32::MAX { Property::Item(i as u32) } else { Property::Any }))]
    pub(super) fn item(i: usize) -> Self {
        if i < u32::MAX as usize {
            Self::Item(i as u32)
        } else {
            Self::Any
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        self is Item && change is Value ==> !out,
        !(self is Item) && self.names(types, Name::Text(types.spelling(length)))
            && (change is Value || change is Descriptor || change is Accessor) ==> out))]
    pub(super) fn may_remove_elements(
        self,
        types: &TypeTable,
        change: Change,
        length: NameId,
    ) -> bool {
        match (change, self) {
            (Change::Value, Self::Item(_)) => false,
            (Change::Value | Change::Descriptor | Change::Accessor, _) => {
                self.overlaps(Property::Field(length), types)
                    || self.overlaps(Property::Element, types)
            }
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        forall |k: Name| #[trigger] self.names(types, k) && other.names(types, k) ==> out,
        (self, other) matches (Property::Item(i), Property::Item(j)) ==> out == (i == j),
        self == other ==> out))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        self matches Self::Item(i) ==> out <= i + 1,
        forall |k: Name| #[trigger] self.names(types, k) && !(k is Entry) ==> item(k, out as nat) || out == u32::MAX))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.supports(types, edit, Reach::Named)))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.supports(types, edit, Reach::Dynamic)))]
    pub(super) fn of_dynamic(edit: Edit, types: &TypeTable) -> Self {
        let needs = Self::of(edit, types);
        match edit.0 {
            Change::Value => needs.join(Self::LIST),
            _ => needs,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub(super) struct Needs {
    length: u32,
    properties: bool,
}

impl Needs {
    pub(super) const LIST: Self = Self {
        length: u32::MAX,
        properties: false,
    };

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
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.0@ == args@.take(vstd::math::min(spread.unwrap_or(args.len()) as int, args@.len() as int)),
    out.1 == if spread is None { Some(args.len()) } else { None }))]
pub(super) fn supplied<T>(args: &[T], spread: Option<usize>) -> (&[T], Option<usize>) {
    match spread {
        Some(i) => (&args[..i.min(args.len())], None),
        None => (args, Some(args.len())),
    }
}
