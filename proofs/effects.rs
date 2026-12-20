verus! {
pub closed spec fn yields(e: Effects) -> bool { e.may_suspend || e.may_reenter }
pub(crate) open spec fn invalidates(e: Effects, watch: Observed) -> bool {
    yields(e) || e.writes_operands
        || e.writes_record && matches!(watch, Observed::Fields | Observed::Contents)
        || e.writes_state && matches!(watch, Observed::Binding | Observed::Contents)
        || e.shrinks_arrays && watch is Length
}

pub closed spec fn collects(e: Effects) -> bool {
    yields(e) || e.allocates && !e.atomic_construction
}

pub(super) open spec fn included(a: Effects, b: Effects, z: Effects) -> bool {
    &&& forall |o: Observed| #[trigger] invalidates(z, o) == (invalidates(a, o) || invalidates(b, o))
    &&& z.may_suspend == (a.may_suspend || b.may_suspend)
    &&& z.may_reenter == (a.may_reenter || b.may_reenter)
    &&& z.host_work == (a.host_work || b.host_work)
    &&& z.task_state == (a.task_state || b.task_state)
    &&& z.allocates == (a.allocates || b.allocates)
    &&& z.repeated_allocations == (a.repeated_allocations || b.repeated_allocations)
    &&& z.unknown_helper_bound == (a.unknown_helper_bound || b.unknown_helper_bound)
    &&& z.failure == a.failure && z.atomic_construction == a.atomic_construction
}
}
