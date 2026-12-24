use std::collections::{BTreeMap, BTreeSet};

/// Functions with a selected variant, and the variant itself, mapped to that variant.
#[derive(Default)]
pub(crate) struct Implementations(pub(super) BTreeMap<u32, u32>);

impl Implementations {
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.sound(), returns self.runs(function)))]
    pub(super) fn of(&self, function: u32) -> u32 {
        self.0.get(&function).copied().unwrap_or(function)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires old(self).sound(), ensures final(self).sound(), old(self).selected(*final(self), generic, variant, out)))]
    pub(super) fn select(&mut self, generic: u32, variant: u32) -> bool {
        self.assign(variant, variant) && self.assign(generic, variant)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires btree_map_inv(&old(self).0), ensures old(self).assigned(*final(self), function, implementation, out)))]
    fn assign(&mut self, function: u32, implementation: u32) -> bool {
        match self.0.insert(function, implementation) {
            Some(previous) => previous == implementation,
            None => true,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.sound(), self.implements(linked@), self.implements(old(reachable)@), btree_set_inv(linked), btree_set_inv(old(reachable)), ensures self.visited(linked@, old(reachable)@, final(reachable)@, call, out), btree_set_inv(final(reachable))))]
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
