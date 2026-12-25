//! Live iterator projections shared by native layouts and boxed references.
use crate::builtin::Home;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum CollectionKind {
    Map,
    Set,
}

impl CollectionKind {
    const fn home(self) -> Home {
        match self {
            Self::Map => Home::MapPrototype,
            Self::Set => Home::SetPrototype,
        }
    }

    pub fn name(self) -> &'static str {
        self.home().name()
    }

    pub const fn descriptor(self) -> u32 {
        self.home().descriptor()
    }

    pub fn from_descriptor(code: u32) -> Option<Self> {
        [Self::Map, Self::Set]
            .into_iter()
            .find(|k| k.descriptor() == code)
    }

    pub fn from_type_name(name: &str) -> Option<Self> {
        match Home::prototype(name).first()? {
            Home::MapPrototype => Some(Self::Map),
            Home::SetPrototype => Some(Self::Set),
            _ => None,
        }
    }

    pub fn entry<T: Copy>(self, args: &[T]) -> Option<Yield<T>> {
        match (self, args) {
            (Self::Map, &[k, v]) => Some(Yield::Pair(k, v)),
            (Self::Set, &[v]) => Some(Yield::Item(v)),
            _ => None,
        }
    }

    pub fn default_view(self) -> CollectionView {
        match self {
            Self::Map => CollectionView::Map(IteratorMethod::Entries),
            Self::Set => CollectionView::SetValues,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Yield<T> {
    Item(T),
    Pair(T, T),
}

impl<T> Yield<T> {
    pub fn entry_kind(&self) -> CollectionKind {
        match self {
            Self::Item(_) => CollectionKind::Set,
            Self::Pair(..) => CollectionKind::Map,
        }
    }

    pub fn materialize<R>(self, item: impl FnOnce(T) -> R, pair: impl FnOnce([T; 2]) -> R) -> R {
        match self {
            Self::Item(value) => item(value),
            Self::Pair(a, b) => pair([a, b]),
        }
    }
}

impl<T: Copy> Yield<T> {
    pub fn key_value(self) -> [T; 2] {
        self.materialize(|value| [value; 2], core::convert::identity)
    }
}

impl<T: Copy + PartialEq> Yield<T> {
    pub fn try_map<U: Copy, E>(
        self,
        mut field: impl FnMut(T) -> Result<U, E>,
    ) -> Result<Yield<U>, E> {
        Ok(match self {
            Self::Item(a) => Yield::Item(field(a)?),
            Self::Pair(a, b) => {
                let first = field(a)?;
                Yield::Pair(first, if a == b { first } else { field(b)? })
            }
        })
    }
}

/// The low bits of the position returned by `json_iter_advance`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IteratorMethod {
    Values = 0,
    Keys = 1,
    Entries = 2,
}

impl IteratorMethod {
    pub fn position(self, index: f64) -> f64 {
        index * 4.0 + f64::from(self as u8)
    }

    pub fn project<T>(self, [key, value]: [T; 2]) -> Yield<T> {
        match self {
            Self::Keys => Yield::Item(key),
            Self::Values => Yield::Item(value),
            Self::Entries => Yield::Pair(key, value),
        }
    }
}

/// `Set.prototype.keys` aliases `values`. Its entries repeat one stored value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CollectionView {
    Map(IteratorMethod),
    SetValues,
    SetEntries,
}

impl CollectionView {
    pub fn source(self) -> CollectionKind {
        match self {
            Self::Map(_) => CollectionKind::Map,
            Self::SetValues | Self::SetEntries => CollectionKind::Set,
        }
    }

    pub fn project<T: Copy>(self, fields: [T; 2]) -> Yield<T> {
        match self {
            Self::Map(method) => method.project(fields),
            Self::SetValues => Yield::Item(fields[0]),
            Self::SetEntries => Yield::Pair(fields[0], fields[0]),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IteratorView {
    Array(IteratorMethod),
    Collection(CollectionView),
}

pub const STRING_ITERATOR: u32 = 38;

macro_rules! views {
    ($($code:literal $name:ident $record:literal => $family:ident($($view:tt)*)),+ $(,)?) => {
        impl IteratorView {
            pub const ALL: &[Self] = &[$(Self::$family($($view)*)),+];

            pub fn name(self) -> &'static str {
                match self { $(Self::$family($($view)*) => stringify!($name),)+ }
            }

            pub fn from_name(name: &str) -> Option<Self> {
                match name { $(stringify!($name) => Some(Self::$family($($view)*)),)+ _ => None }
            }

            fn record_name(self) -> &'static str {
                match self { $(Self::$family($($view)*) => $record,)+ }
            }

            fn from_record_name(name: &str) -> Option<Self> {
                match name { $($record => Some(Self::$family($($view)*)),)+ _ => None }
            }

            pub fn descriptor(self) -> u32 {
                match self { $(Self::$family($($view)*) => $code,)+ }
            }

            pub fn from_descriptor(code: u32) -> Option<Self> {
                match code { $($code => Some(Self::$family($($view)*)),)+ _ => None }
            }
        }
    }
}

use CollectionView::*;
use IteratorMethod::*;

views! {
    26 ArrayValues "array_values" => Array(Values),
    27 ArrayKeys "array_keys" => Array(Keys),
    28 ArrayEntries "array_entries" => Array(Entries),
    29 MapValues "map_values_box" => Collection(Map(Values)),
    30 MapKeys "map_keys_box" => Collection(Map(Keys)),
    31 MapEntries "map_entries_box" => Collection(Map(Entries)),
    32 SetValues "set_values_box" => Collection(SetValues),
    33 SetEntries "set_entries_box" => Collection(SetEntries),
}

impl IteratorView {
    pub fn home(self) -> Home {
        match self {
            Self::Array(_) => Home::ArrayIteratorPrototype,
            Self::Collection(Map(_)) => Home::MapIteratorPrototype,
            Self::Collection(SetValues | SetEntries) => Home::SetIteratorPrototype,
        }
    }

    pub fn brand(self) -> &'static str {
        self.home().name()
    }
}

/// Iterating a collection creates a cursor. Iterating an iterator reuses it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IterableRecord {
    Collection(CollectionKind),
    Iterator(IteratorView),
}

impl IterableRecord {
    pub fn from_type_name(name: &str) -> Option<Self> {
        CollectionKind::from_type_name(name)
            .map(Self::Collection)
            .or_else(|| IteratorView::from_name(name).map(Self::Iterator))
    }

    pub fn view(self) -> IteratorView {
        match self {
            Self::Collection(kind) => IteratorView::Collection(kind.default_view()),
            Self::Iterator(view) => view,
        }
    }

    pub fn descriptor(self) -> u32 {
        match self {
            Self::Collection(kind) => kind.descriptor(),
            Self::Iterator(view) => view.descriptor(),
        }
    }

    pub fn record_name(self) -> &'static str {
        match self {
            Self::Collection(CollectionKind::Map) => "map_box",
            Self::Collection(CollectionKind::Set) => "set_box",
            Self::Iterator(view) => view.record_name(),
        }
    }

    pub fn from_record_name(name: &str) -> Option<Self> {
        [CollectionKind::Map, CollectionKind::Set]
            .map(Self::Collection)
            .into_iter()
            .find(|r| r.record_name() == name)
            .or_else(|| IteratorView::from_record_name(name).map(Self::Iterator))
    }
}
