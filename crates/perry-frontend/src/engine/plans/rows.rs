use super::ExprIdx;

/// The rows of the sites that have one, in the order of the sites.
pub(crate) struct SiteRows<V, K = ExprIdx> {
    sites: Vec<K>,
    rows: Vec<V>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V, K: Copy + Ord> SiteRows<V, K> {
    #[cfg_attr(verus_keep_ghost, verus_spec(row => requires self.ready(), ensures row.is_some() == self.names(site), row matches Some(row) ==> *row == self.row(site)))]
    pub(crate) fn get(&self, site: K) -> Option<&V> {
        match self.sites.binary_search(&site) {
            Ok(at) => self.rows.get(at),
            Err(_) => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(at => requires old(self).ready(), initial.requires(()), ensures final(self).ready(), final(self).keeps(old(self)), final(self).holds(site, at)))]
    fn place(&mut self, site: K, initial: impl FnOnce() -> V) -> usize {
        match self.sites.binary_search(&site) {
            Ok(at) => at,
            Err(at) => {
                self.sites.insert(at, site);
                self.rows.insert(at, initial());
                at
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(requires old(self).ready(), ensures final(self).ready(), final(self).keeps(old(self))))]
    pub(crate) fn clear(&mut self) {
        self.sites.clear();
        self.rows.clear();
    }
}

#[cfg(not(verus_keep_ghost))]
impl<V, K: Copy + Ord> SiteRows<V, K> {
    pub(crate) fn get_mut(&mut self, site: K) -> Option<&mut V> {
        let at = self.sites.binary_search(&site).ok()?;
        self.rows.get_mut(at)
    }

    pub(crate) fn entry(&mut self, site: K, initial: impl FnOnce() -> V) -> &mut V {
        let at = self.place(site, initial);
        &mut self.rows[at]
    }

    pub(crate) fn set(&mut self, site: K, value: V)
    where
        V: Copy,
    {
        *self.entry(site, || value) = value;
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (K, &V)> {
        self.sites.iter().copied().zip(&self.rows)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<V, K> Default for SiteRows<V, K> {
    fn default() -> Self {
        Self {
            sites: Vec::new(),
            rows: Vec::new(),
        }
    }
}
