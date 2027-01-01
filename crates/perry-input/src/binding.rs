//! Lexical declarations and HIR identities, prior to specialization.
use perry_mir::BuiltinHome;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GeneratorKind {
    Sync,
    Async,
}

impl GeneratorKind {
    pub fn of_home(home: BuiltinHome) -> Option<Self> {
        match home {
            BuiltinHome::GeneratorPrototype => Some(Self::Sync),
            BuiltinHome::AsyncGeneratorPrototype => Some(Self::Async),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Default, Debug)]
pub struct LocalFlags(u16);

impl LocalFlags {
    pub const INFERRED: Self = Self(1 << 0);
    pub const ASSERTED: Self = Self(1 << 1);
    pub const NON_NULL_ASSERTION: Self = Self(1 << 2);
    pub const GENERATED: Self = Self(1 << 3);
    pub const PARAM: Self = Self(1 << 4);
    pub const PARAM_ANNOTATED: Self = Self(1 << 5);
    pub const MODULE: Self = Self(1 << 6);
    pub const INPUT_ONLY_TYPE: Self = Self(1 << 7);
    pub const STATIC_FIELD: Self =
        Self((1 << 8) | Self::INFERRED.0 | Self::GENERATED.0 | Self::MODULE.0);
    pub const TYPE_SOURCE: Self = Self(1 << 14);
    pub const SCALED: Self = Self(1 << 15);
    pub const ELEMENT_WRITTEN: Self = Self(1 << 9);
    pub const INSPECT: Self = Self(1 << 10);
    pub const TYPED_USE: Self = Self(1 << 11);
    pub const DYNAMIC_USE: Self = Self(1 << 12);
    pub const INSPECT_TYPED: Self = Self(Self::INSPECT.0 | Self::TYPED_USE.0);
    pub const SWITCH_PARAMETER: Self = Self(1 << 13);
    pub fn is_explicit(self) -> bool {
        !self.intersects(Self(Self::GENERATED.0 | Self::INFERRED.0))
    }
    pub const MODULE_OR_PARAM: Self = Self(Self::MODULE.0 | Self::PARAM.0);
    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }
    pub fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
    pub fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InitialValue {
    #[default]
    Supplied,
    Undefined,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ClassId(pub u32);
impl ClassId {
    pub fn of(class: &perry_hir::ir::Class) -> Option<Self> {
        (!is_object_literal(&class.name)).then_some(Self(class.id))
    }
}

pub fn is_object_literal(name: &str) -> bool {
    name.starts_with("__AnonShape_")
}
