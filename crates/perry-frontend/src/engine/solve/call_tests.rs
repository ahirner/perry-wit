use super::body::Effect;
use super::{
    body::{Call, Inputs, Summary},
    index::Evidence,
    member::{Member, Port},
    property::Property,
    tests::owner,
    *,
};
use crate::engine::relation::Place;

#[test]
fn recursive_set_includes_each_back_edge_once() {
    for (n, stride) in [(2, 0), (4, 0), (8, 0), (16, 0), (17, 32)] {
        let mut graph = Kernel::default();
        let mut code = Summary {
            requests: vec![Ty::OPEN; 2],
            parameters: vec![0],
            effects: vec![
                Effect::Copy(0, Place::Result),
                Effect::Copy(1, Place::Result),
            ],
            ..Default::default()
        };
        let template = TemplateId(1);
        let site = Call {
            callee: template,
            inputs: Inputs {
                arguments: vec![0],
                spread: None,
                receiver: None,
                result: 1,
            },
        };
        code.effects.push(Effect::Invoke(0));
        code.calls.push(site);
        let id = graph.frames.allocate(template);
        let program = [Summary::default(), code];
        let ctx = Context::new();
        let types = TypeTable::new(&ctx);
        let layouts = crate::engine::layout::Layouts::new(&ctx);
        let kernel::Closure::Specialized(plans) =
            graph.inspect(&program, &types, layouts).unwrap().unwrap()
        else {
            panic!()
        };
        assert!(
            plans[0]
                .registers
                .iter()
                .all(|d| d.site.access == crate::engine::types::Access::Pending)
        );
        assert!(graph.wave().is_empty());
        assert_eq!(graph.frames.targets.as_slice().len(), 1);
        assert_eq!(graph.frames.targets[0].id, id);
        let code = &program[template.index()];
        let source = id.local(code.parameters[0]);
        let result = id.resolve(Place::Result);
        let mut values = Vec::new();
        for _ in 0..n {
            for _ in 0..stride {
                graph.object();
            }
            values.push(Value::dynamic(Provenance::Object(graph.object())));
        }
        assert_eq!(graph.read(result, id, &types), Evidence::Pending);
        let count = graph.rows.offers;
        for &value in &values {
            graph.add(source, value);
        }
        assert_eq!(graph.values(result), values);
        assert_eq!(graph.wave(), [Reader(id, 0)]);
        let stable = graph.rows.offers;
        assert!(stable - count <= 5 * n);
        let slots = graph.frames.items.len();
        for _ in 0..n {
            graph.edge(source, source);
            assert_eq!(graph.values(result), values);
        }
        assert_eq!(graph.rows.offers, stable);
        assert_eq!(graph.frames.items.len(), slots);
        assert!(graph.wave().is_empty());
    }
}

#[test]
fn allocation_transfers_follow_new_slots_actuals_and_subscriptions() {
    let mut graph = Kernel::default();
    let mut code = Summary {
        requests: vec![Ty::OPEN; 2],
        parameters: vec![0, 1],
        ..Default::default()
    };
    let types = TypeTable::fixture();
    let id = graph.frames.allocate(TemplateId::INIT);
    let object = graph.object();
    let base = id.local(code.parameters[0]);
    let arg = id.local(code.parameters[1]);
    let [first, second] = [(); 2].map(|_| Value::dynamic(Provenance::Object(graph.object())));
    graph.add(base, Value::dynamic(Provenance::Object(object)));
    graph.add(arg, first);
    graph.wave();
    let mut outputs = Vec::new();
    for i in 0..16 {
        let key = Property::Item(i);
        let read = graph.slot();
        graph.data(&types, object, key, Port::Read(read));
        assert_eq!(graph.read(read, owner(), &types), Evidence::Pending);
        code.effects.push(Effect::Access(Member {
            base: 0,
            receiver: 0,
            key: member::Key::Fixed(key),
            edit: member::Edit::Data(Port::Write(1)),
        }));
        graph.members(id, &code, &types);
        assert_eq!(graph.wave(), [Reader(id, 0)]);
        assert_eq!(graph.values(read), [first]);
        let stable = graph.rows.offers;
        graph.members(id, &code, &types);
        assert_eq!(graph.rows.offers, stable);
        outputs.push(read);
    }
    graph.add(arg, second);
    assert_eq!(graph.wave(), [Reader(id, 0)]);
    for slot in outputs {
        assert_eq!(graph.values(slot), [first, second]);
    }
}
