use super::{events::Point, tests::owner, transfer::Evidence, *};

#[test]
fn incompatible_array_alternatives_leave_storage_unchanged() {
    let mut graph = Kernel::default();
    let mut types = TypeTable::new();
    let [list, tuple, other] = [(); 3].map(|_| graph.object());
    let numbers = graph.element(list).slot;
    let positional = graph.element(tuple).slot;
    let dynamic = graph.element(other).slot;
    let item = graph.slot();
    let source = Value::scalar(Ty::NUMBER);
    graph.add(item, source);
    graph.list_input(list, item, &types);
    graph.add(dynamic, Value::dynamic(Provenance::UNKNOWN));
    let choice = graph.slot();
    for input in [numbers, dynamic, positional] {
        graph.edge(input, choice);
    }
    let fixed = types.tuple(&[Ty::STRING, Ty::BOOLEAN]);
    let array = types.array(Ty::NUMBER);
    let joined = types.union(&[fixed, array]);
    assert_eq!(types.alternatives(&joined).len(), 2);
    assert_eq!(graph.read(choice, owner()), Evidence::Mixed);
    assert_eq!(graph.values(numbers), [source]);
    assert!(graph.values(positional).is_empty());
}

#[test]
fn merging_equal_layouts_resubscribes_readers_of_the_retired_location() {
    let mut graph = Kernel::default();
    let [earlier, left, right] = [(); 3].map(|_| graph.slot());
    graph.add(left, Value::scalar(Ty::NUMBER));
    assert_eq!(graph.read(right, owner()), Evidence::Pending);
    graph.edge(left, right);
    assert_eq!(graph.wave(), [Reader::Body(owner())]);
    graph.read(right, owner());
    graph.seed(left, transfer::Input::Omitted);
    assert_eq!(graph.wave(), [Reader::Body(owner())]);
    assert_eq!(graph.read(right, owner()), Evidence::Mixed);
    assert!(graph.values(right).contains(&Value::scalar(Ty::VOID)));
    let callback = IdxVec::<InvocationId, ()>::default().next_id();
    graph.readers.active_site = Some((owner(), Some(Point::Invocation(callback))));
    graph.read(right, owner());
    graph.readers.finish_evaluation();
    graph.add(earlier, Value::scalar(Ty::STRING));
    graph.edge(earlier, left);
    let wave = graph.wave();
    assert!(wave.contains(&Reader::Body(owner())));
    assert!(wave.contains(&Reader::Callback(callback)));
    graph.edge(earlier, left);
    assert!(graph.wave().is_empty());
}

#[test]
fn nested_array_joins_reach_a_fixed_point_in_one_pass() {
    let mut types = TypeTable::new();
    let mut graph = Kernel::default();
    let nested = types.array(Ty::NUMBER);
    let item = types.array(nested);
    let inputs = [(); 2].map(|_| Value {
        ty: item,
        origin: Provenance::one(graph.object()),
    });
    let slot = graph.slot();
    assert_eq!(graph.read(slot, owner()), Evidence::Pending);
    let impossible = Value::scalar(Ty::NEVER);
    graph.add(slot, impossible);
    assert_eq!(graph.read(slot, owner()), Evidence::One(impossible));
    for _ in 0..2 {
        graph.add(slot, impossible);
        for value in inputs {
            graph.add(slot, value);
        }
        assert_eq!(graph.values(slot), [impossible, inputs[0], inputs[1]]);
    }
}
