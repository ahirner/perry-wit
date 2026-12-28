use super::property::{Members, Part, Property, Provenance, Selector};
use rustc_hash::FxHashMap;

#[cfg(test)]
mod tests;

type Key = (Part, Property);
#[derive(Clone, Copy)]
pub(in crate::engine::solve) struct PropertyReads {
    pub(super) empty: bool,
    pub(in crate::engine::solve) deferred: Members,
    pub(in crate::engine::solve) missing: Option<Provenance>,
}

#[derive(Default)]
pub(in crate::engine::solve) struct ShapeReads {
    pub(in crate::engine::solve) chain: Option<Provenance>,
    pub(in crate::engine::solve) reads: Option<PropertyReads>,
    inventory: [Option<Box<[Key]>>; 2],
    pub(super) projections: FxHashMap<Selector, (Provenance, Members)>,
}
