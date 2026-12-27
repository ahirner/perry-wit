#[derive(Clone, Copy)]
pub(crate) struct Boundary {
    pub entry: bool,
    pub wit: bool,
    pub specialized: bool,
    pub atomic: bool,
    pub asynchronous: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Boundary {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns !self.visible()))]
    pub(crate) fn private(self) -> bool {
        !self.entry && !self.wit && !self.specialized && !self.atomic && !self.asynchronous
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Comparison {
    pub target: usize,
    pub same_signature: bool,
    pub same_region: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
enum Route {
    Open,
    Protected,
    Keep,
    Alias(usize),
}

#[derive(Clone, Copy)]
pub(crate) struct Edge {
    pub caller: usize,
    pub target: usize,
    pub asynchronous: bool,
}

struct Incoming {
    sites: Vec<usize>,
    asynchronous: bool,
}

pub(crate) struct Routing {
    rows: Vec<Route>,
    before: Vec<Edge>,
    callers: Vec<Incoming>,
}

pub(crate) struct Checked(Routing);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Routing {
    #[cfg_attr(verus_keep_ghost,verus_spec(plan => ensures plan.empty(size), plan.edges() == before@))]
    pub(crate) fn new(size: usize, before: Vec<Edge>) -> Self {
        let mut callers = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant
            callers.len()==it.index@, incoming(callers@,before@,0)
        ))]
        for _ in 0..size {
            callers.push(Incoming {
                sites: Vec::new(),
                asynchronous: false,
            });
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant
            callers.len()==size, incoming(callers@,before@,it.index@ as int)
        ))]
        for (site, edge) in before.iter().enumerate() {
            if edge.target < size {
                let row = &mut callers[edge.target];
                row.sites.push(site);
                row.asynchronous |= edge.asynchronous;
            }
        }
        Self {
            rows: vec![Route::Open; size],
            before,
            callers,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.valid(), ensures self.sites_of(index,out)))]
    pub(crate) fn sites(&self, index: usize) -> &[usize] {
        match self.callers.get(index) {
            Some(row) => &row.sites,
            None => &[],
        }
    }

    /// The first decision owns the symbol. Only a previously retained private
    /// definition can be the destination of a call.
    #[cfg_attr(verus_keep_ghost,verus_spec(result => requires old(self).valid(), ensures old(self).step(*final(self),source,boundary,candidate,result)))]
    pub(crate) fn visit(
        &mut self,
        source: usize,
        boundary: Boundary,
        candidate: Option<Comparison>,
    ) -> Option<usize> {
        if source >= self.rows.len() || self.rows[source] != Route::Open {
            return None;
        }
        if !boundary.private() || self.callers[source].asynchronous {
            self.rows[source] = Route::Protected;
            return None;
        }
        if let Some(other) = candidate {
            let target = other.target;
            if other.same_signature
                && other.same_region
                && target < self.rows.len()
                && self.rows[target] == Route::Keep
            {
                self.rows[source] = Route::Alias(target);
                return Some(target);
            }
        }
        self.rows[source] = Route::Keep;
        None
    }

    /// The slot is the live callee attribute. Readback checks symbol identity
    /// independently of the Clone implementation.
    #[cfg_attr(verus_keep_ghost,verus_spec(ok => requires self.valid(), ensures
        ok == self.editable(site, observed, names.len() as nat),
        ok ==> vstd::pervasive::cloned(names@[self.dest(self.edges()[site as int].target as int)], *final(slot)),
        !ok ==> *final(slot) == *old(slot)
    ))]
    pub(crate) fn redirect<T: Clone>(
        &self,
        site: usize,
        observed: Option<usize>,
        names: &[T],
        slot: &mut T,
    ) -> bool {
        let Some(edge) = self.before.get(site) else {
            return false;
        };
        if edge.asynchronous || observed != Some(edge.target) {
            return false;
        }
        let Some(Route::Alias(target)) = self.rows.get(edge.target) else {
            return false;
        };
        let Some(name) = names.get(*target) else {
            return false;
        };
        *slot = name.clone();
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.routed(original,actual)))]
    fn consistent(&self, original: Edge, actual: Edge) -> bool {
        if original.caller != actual.caller
            || original.target >= self.rows.len()
            || original.asynchronous != actual.asynchronous
        {
            return false;
        }
        let expected = match self.rows[original.target] {
            Route::Alias(target) => target,
            _ => original.target,
        };
        actual.target == expected && (!actual.asynchronous || actual.target == original.target)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => requires self.valid(), ensures
        out.is_some() == (after.len()==self.edges().len() && self.matches_calls(after@,after.len() as int)),
        out matches Some(checked) ==> checked.plan() == self && checked.safe(after@)
    ))]
    pub(crate) fn check(self, after: &[Edge]) -> Option<Checked> {
        if self.before.len() != after.len() {
            return None;
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(it => invariant
            self.matches_calls(after@,it.index@ as int)
        ))]
        for (i, call) in after.iter().enumerate() {
            if !self.consistent(self.before[i], *call) {
                return None;
            }
        }
        Some(Checked(self))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Checked {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => requires self.plan().valid(), ensures self.plan().erasure(index,out)))]
    pub(crate) fn erase(&self, index: usize) -> bool {
        matches!(self.0.rows.get(index), Some(Route::Alias(_)))
    }
}
