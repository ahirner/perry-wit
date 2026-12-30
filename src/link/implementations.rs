use std::collections::{BTreeMap, BTreeSet};

/// Functions with a selected variant, and the variant itself, mapped to that variant.
#[derive(Default)]
pub(crate) struct Implementations(pub(super) BTreeMap<u32, u32>);

impl Implementations {
    pub(super) fn of(&self, function: u32) -> u32 {
        self.0.get(&function).copied().unwrap_or(function)
    }

    pub(super) fn select(&mut self, generic: u32, variant: u32) -> bool {
        self.assign(variant, variant) && self.assign(generic, variant)
    }

    fn assign(&mut self, function: u32, implementation: u32) -> bool {
        match self.0.insert(function, implementation) {
            Some(previous) => previous == implementation,
            None => true,
        }
    }

    pub(super) fn visit(
        &self,
        call: u32,
        linked: &BTreeSet<u32>,
        reachable: &mut BTreeSet<u32>,
    ) -> Option<u32> {
        let function = self.of(call);
        if !linked.contains(&function) && reachable.insert(function) {
            Some(function)
        } else {
            None
        }
    }
}
