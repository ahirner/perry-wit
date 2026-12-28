use super::*;
use crate::engine::types::ExceptionSpan;

pub(crate) type ExceptionDisplays = Pool<ExceptionSpan, ExceptionDisplay>;
/// What a reader observes of a property, from least to most.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum MemberRead {
    /// Assignment and deletion can encounter a frozen built-in member.
    Integrity,
    /// A key test observes presence without reading the value.
    Presence,
    /// The value of a member under a key the reader does not name.
    Wildcard,
    /// The value of a member under a key the reader names, so calls through the reader reach it.
    Exact,
}

#[derive(Clone, Copy, Default)]
pub(in crate::engine) struct TemplateUse {
    /// Head of the list of boxed closure identities.
    pub(in crate::engine) arm: Option<BoxedId>,
    reader: Option<(InstanceId, MemberRead)>,
}

impl TemplateUse {
    fn observe(&mut self, reader: InstanceId, observed: MemberRead) -> bool {
        if self.reader.is_none_or(|(_, prior)| observed > prior) {
            self.reader = Some((reader, observed));
            true
        } else {
            false
        }
    }

    pub(in crate::engine) fn installed(self) -> bool {
        self.arm.is_some()
            || self
                .reader
                .is_some_and(|(_, read)| read <= MemberRead::Presence)
    }
}

/// Facts shared by all reachable functions and their module initializer.
#[derive(Debug, Default)]
pub(crate) struct ProgramFlags {
    /// Inline scalar bitmask (following `cranelift-bitset`'s `ScalarBitSet` pattern) for the
    /// fixed `DynamicSource` flags without heap allocation.
    sources: u64,
    pub(crate) homes: Homes,
    pub(crate) reads_function_name: bool,
    pub(crate) reads_function_length: bool,
    pub(crate) throws_symbol: bool,
    pub(crate) uses_global_this: bool,
    pub(crate) reads_prototype: bool,
    pub(crate) reads_to_string_tag: bool,
    pub(super) mutates_dynamic: bool,
    pub(super) shows_descriptors: bool,
    pub(super) coerces_indexed_property: bool,
    pub(super) assigns_object_to_dynamic: bool,
    pub(super) tests_integrity: bool,
}

impl ProgramFlags {
    pub(super) fn observes(&self, source: DynamicSource) -> bool {
        (self.sources & (1u64 << source.index())) != 0
    }
    pub(crate) fn sparse_arrays(&self) -> bool {
        self.observes(DynamicSource::SparseArrays)
    }
    pub(crate) fn error_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[Home::ErrorPrototype]))
    }
    pub(crate) fn bigint_array_views(&self) -> bool {
        self.homes.intersects(Homes::of(&[
            Home::BigInt64ArrayPrototype,
            Home::BigUint64ArrayPrototype,
        ]))
    }
    pub(in crate::engine) fn observes_integrity(&self) -> bool {
        self.mutates_dynamic || self.shows_descriptors || self.tests_integrity
    }
}
