use super::body::Effect;
use super::{
    body::{Call, Summary},
    member::{Member, Port},
    property::{Part, Property},
    tests::owner,
    transfer::Evidence,
    *,
};
use crate::engine::relation::Action;

#[test]
fn recursive_set_includes_each_back_edge_once() {
    for (n, stride) in [(2, 0), (4, 0), (8, 0), (16, 0), (17, 32)] {
        let mut graph = Kernel::default();
        let mut code = Summary {
            size: 2,
            parameters: vec![0],
            effects: vec![
                Effect::Direct(Action::Return(0)),
                Effect::Direct(Action::Return(1)),
            ],
            ..Default::default()
        };
        let template = TemplateId::test_id(1);
        let site = Call {
            callee: template,
            arguments: vec![0],
            spread: None,
            receiver: None,
            result: 1,
        };
        code.calls.push(site);
        let id = graph.enter(template);
        let mut program = IdxVec::default();
        program.push(None);
        program.push(Some(code));
        assert!(matches!(
            graph.close(&program, &TypeTable::new()).unwrap(),
            kernel::Closure::Specialized
        ));
        assert_eq!(graph.frames.items[id].calls, [id]);
        let code = program[template].as_ref().unwrap();
        let source = graph.parameter(id, code, 0);
        let result = code
            .binding(id)
            .resolve(crate::engine::relation::Place::Result)
            .unwrap();
        let mut values = Vec::new();
        for _ in 0..n {
            for _ in 0..stride {
                graph.object();
            }
            values.push(Value::dynamic(Provenance::Object(graph.object())));
        }
        let count = graph.rows.offers;
        for &value in &values {
            graph.add(source, value);
        }
        assert_eq!(graph.values(result), values);
        let stable = graph.rows.offers;
        assert!(stable - count <= 5 * n);
        let slots = graph.frames.items.len();
        for _ in 0..n {
            graph.edge(source, source);
            assert_eq!(graph.values(result), values);
        }
        assert_eq!(graph.rows.offers, stable);
        assert_eq!(graph.frames.items.len(), slots);
    }
}

#[test]
fn allocation_transfers_follow_new_slots_actuals_and_subscriptions() {
    let mut graph = Kernel::default();
    let mut code = Summary {
        size: 2,
        parameters: vec![0, 1],
        ..Default::default()
    };
    let types = TypeTable::new();
    let id = graph.enter(TemplateId::INIT);
    let object = graph.object();
    let base = graph.parameter(id, &code, 0);
    let arg = graph.parameter(id, &code, 1);
    let [first, second] = [(); 2].map(|_| Value::dynamic(Provenance::Object(graph.object())));
    graph.add(base, Value::dynamic(Provenance::Object(object)));
    graph.add(arg, first);
    graph.wave();
    let mut outputs = Vec::new();
    for i in 0..16 {
        let key = Property::Item(i);
        let read = graph.slot();
        graph.data(&types, object, key, Port::Read(read));
        assert_eq!(graph.read(read, owner()), Evidence::Pending);
        code.effects.push(Effect::Access(Member {
            base: 0,
            receiver: 0,
            part: Part::Data,
            key: member::Key::Fixed(key),
            port: Port::Write(1),
        }));
        graph.members(id, &code, &types);
        assert_eq!(graph.wave(), [Reader::Body(id)]);
        assert_eq!(graph.values(read), [first]);
        let stable = graph.rows.offers;
        graph.members(id, &code, &types);
        assert_eq!(graph.rows.offers, stable);
        outputs.push(read);
    }
    graph.add(arg, second);
    assert_eq!(graph.wave(), [Reader::Body(id)]);
    for slot in outputs {
        assert_eq!(graph.values(slot), [first, second]);
    }
}
