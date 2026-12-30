verus! {
use crate::{law::inserts, ordered};
broadcast use table::placed;
mod table {
    use super::*;
    impl<V, K> SiteRows<V, K> {
        pub(crate) open(super) spec fn ready(&self) -> bool { ordered(self.sites@) && self.sites@.no_duplicates() && self.sites@.len() == self.rows@.len() }
        pub(crate) open(super) spec fn table(&self) -> Map<K, V> { Map::new(self.sites@.to_set(), |site: K| self.rows@[self.sites@.index_of(site)]) }
    }
    pub(super) broadcast proof fn placed<V, K>(before: &SiteRows<V, K>, after: &SiteRows<V, K>, at: int, site: K, row: V)
        requires before.ready(), 0 <= at <= before.sites@.len(), !before.sites@.contains(site),
            after.sites@ == #[trigger] before.sites@.insert(at, site), after.rows@ == #[trigger] before.rows@.insert(at, row),
        ensures #[trigger] before.table().submap_of(after.table()),
    {
        assert forall |site: K| #[trigger] before.table().contains_key(site) implies after.table().contains_key(site) && after.table()[site] == before.table()[site] by {
            let i = before.sites@.index_of(site);
            assert(after.sites@[if i < at { i } else { i + 1 }] == site);
        }
    }
}
}
