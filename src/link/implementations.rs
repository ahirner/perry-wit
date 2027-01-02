use std::collections::{BTreeMap, BTreeSet};

/// Functions with a selected variant, and the variant itself, mapped to that variant.
#[derive(Default)]
pub(crate) struct Implementations(pub(super) BTreeMap<u32, u32>);

impl Implementations {
    pub(super) fn of(&self, function: u32) -> u32 {
        self.0.get(&function).copied().unwrap_or(function)
    }

    pub(super) fn select(&mut self, generic: u32, variant: u32) -> bool {
        let admitted = self.admits(generic, variant) && self.admits(variant, variant);
        if admitted {
            self.0.insert(variant, variant);
            self.0.insert(generic, variant);
        }
        admitted
    }

    fn admits(&self, function: u32, variant: u32) -> bool {
        match self.0.get(&function) {
            Some(selected) => *selected == variant,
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
