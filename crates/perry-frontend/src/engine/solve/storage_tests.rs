use super::*;
#[test]
fn incompatible_array_alternatives_leave_storage_unchanged() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new();
    let numbers = facts.alloc(Ty::NUMBER);
    facts.declared_arrays.insert(numbers.index());
    let array = types.tracked_array_ty(Ty::NUMBER, numbers);
    let dynamic = types.array(Ty::DYNAMIC);
    let joined = types.union(&[array, dynamic]);
    facts.join_layouts(&mut types, joined);
    assert_eq!(facts[numbers], Ty::NUMBER);

    let origin = facts.alloc(Ty::BOTTOM);
    let tuple = types.tuple(&[Ty::STRING, Ty::BOOLEAN]);
    let positional = types.array_at(tuple, origin);
    let joined = types.union(&[positional, array]);
    facts.join_layouts(&mut types, joined);
    assert_eq!(facts[origin], Ty::BOTTOM);
}

#[test]
fn merging_equal_layouts_resubscribes_readers_of_the_retired_location() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new();
    let earlier = facts.alloc(Ty::NUMBER);
    let left = facts.alloc(Ty::NUMBER);
    let right = facts.alloc(Ty::NUMBER);

    let reader = IdxVec::<InstanceId, ()>::default().next_id();

    facts.read_storage(reader, right);
    let a = types.tracked_array_ty(Ty::NUMBER, left);
    let b = types.tracked_array_ty(Ty::NUMBER, right);
    let choices = types.union(&[a, b]);
    let view = facts.join_layouts(&mut types, choices);
    let mut wave = std::collections::VecDeque::new();
    facts.pending.drain(&mut wave);
    assert_eq!(wave, [Reader::Body(reader)]);
    facts.read_storage(reader, right);
    facts.write(&mut types, left, Ty::VOID);
    facts.pending.drain(&mut wave);
    assert_eq!(wave, [Reader::Body(reader)]);
    assert!(types.may_be_undefined(facts[right]));

    let call = IdxVec::<InvocationId, ()>::default().next_id();
    facts.subscriptions.active_site = Some((reader, Some(Point::Invocation(call))));
    assert_eq!(facts.join_layouts(&mut types, choices), view);
    facts.subscriptions.active_site = None;
    facts.merge_layouts(&mut types, earlier, left);
    facts.pending.drain(&mut wave);
    assert_eq!(wave, [Reader::Callback(call)]);
    assert_eq!(facts.resolve(right).0, earlier);
    assert_eq!(facts.join_layouts(&mut types, choices), view);
}

#[test]
fn nested_array_joins_reach_a_fixed_point_in_one_pass() {
    let mut types = TypeTable::new();
    let mut facts = Facts::new();
    let [a, b] = [(); 2].map(|_| {
        let row = types.tracked_array_ty(Ty::NUMBER, facts.alloc(Ty::NUMBER));
        types.tracked_array_ty(row, facts.alloc(row))
    });
    let slot = facts.alloc(Ty::BOTTOM);
    facts.write(&mut types, slot, Ty::NEVER);
    assert_eq!(facts[slot], Ty::NEVER, "empty cell stayed pending");
    assert!(!facts.join(&mut types, slot, Ty::NEVER));
    facts.write(&mut types, slot, a);
    facts.write(&mut types, slot, b);
    for input in [a, b] {
        assert!(!facts.join(&mut types, slot, input));
    }
}
