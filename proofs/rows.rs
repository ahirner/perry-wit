verus! {
use crate::{law::inserts, ordered};
broadcast use { inserts, table::placed };
mod table {
    use super::*;
    impl<V, K> SiteRows<V, K> {
        pub(crate) open(super) spec fn ready(&self) -> bool { ordered(self.sites@) && self.sites@.no_duplicates() && self.sites@.len() == self.rows@.len() }
        pub(crate) open(super) spec fn names(&self, site: K) -> bool { self.sites@.contains(site) }
        pub(crate) open(super) spec fn row(&self, site: K) -> V { self.rows@[self.sites@.index_of(site)] }
        pub(crate) open(super) spec fn holds(&self, site: K, at: usize) -> bool { at < self.rows@.len() && self.sites@[at as int] == site }
        /// A site that has a row keeps it.
        pub(crate) open(super) spec fn keeps(&self, before: &Self) -> bool {
            forall |site: K| #[trigger] before.names(site) ==> self.names(site) && self.row(site) == before.row(site)
        }
    }
    pub(super) broadcast proof fn placed<V, K>(before: &SiteRows<V, K>, after: &SiteRows<V, K>, at: int, site: K, row: V)
        requires before.ready(), 0 <= at <= before.sites@.len(), !before.names(site),
            after.sites@ == #[trigger] before.sites@.insert(at, site), after.rows@ == #[trigger] before.rows@.insert(at, row),
        ensures after.sites@.no_duplicates(), #[trigger] after.keeps(before),
    {
        assert forall |site: K| #[trigger] before.names(site) implies after.names(site) && after.row(site) == before.row(site) by {
            let i = before.sites@.index_of(site);
            assert(after.sites@[if i < at { i } else { i + 1 }] == site);
        }
    }
}
}
