use super::{index::Evidence, tests::owner, *};
use perry_mir::site::{Route, Wire};

#[test]
fn incompatible_array_alternatives_leave_storage_unchanged() {
    let mut graph = Kernel::default();
    let mut types = TypeTable::fixture();
    let [list, tuple, other] = [(); 3].map(|_| graph.object());
    let numbers = graph.element(list);
    let positional = graph.element(tuple);
    let dynamic = graph.element(other);
    let item = graph.slot();
    let source = Value::scalar(Ty::NUMBER);
    graph.add(item, source);
    graph.access(
        &types,
        member::Object::Local(list),
        property::Selector::Member(property::Part::Data, property::Property::Element),
        member::Port::Write(item),
    );
    graph.add(dynamic, Value::dynamic(Provenance::Open));
    let choice = graph.slot();
    for input in [numbers, dynamic, positional] {
        graph.edge(input, choice);
    }
    let fixed = types.tuple(&[Ty::STRING, Ty::BOOLEAN]);
    let array = types.array(Ty::NUMBER);
    let joined = types.union(&[fixed, array]);
    assert_eq!(types.alternatives(&joined).len(), 2);
    assert_eq!(graph.read(choice, owner(), &types), Evidence::Mixed);
    assert_eq!(graph.values(numbers), [source]);
    assert!(graph.values(positional).is_empty());
}

#[test]
fn merging_equal_layouts_resubscribes_readers_of_the_retired_location() {
    let mut graph = Kernel::default();
    let types = TypeTable::fixture();
    let [earlier, left, right] = [(); 3].map(|_| graph.slot());
    graph.add(left, Value::scalar(Ty::NUMBER));
    assert_eq!(graph.read(right, owner(), &types), Evidence::Pending);
    graph.edge(left, right);
    assert_eq!(graph.wave(), [Reader(owner(), 0)]);
    graph.read(right, owner(), &types);
    graph.add(left, Value::scalar(Ty::VOID));
    assert_eq!(graph.wave(), [Reader(owner(), 0)]);
    assert!(graph.values(right).contains(&Value::scalar(Ty::VOID)));
    let callback = Reader(InstanceId(0), 1);
    graph
        .rows
        .subscribe(index::Node::Slot(right), callback, &types);
    graph.add(earlier, Value::scalar(Ty::STRING));
    graph.edge(earlier, left);
    let wave = graph.wave();
    assert!(wave.contains(&Reader(owner(), 0)));
    assert!(wave.contains(&callback));
    graph.edge(earlier, left);
    assert!(graph.wave().is_empty());
}

#[test]
fn nested_array_joins_reach_a_fixed_point_in_one_pass() {
    let mut types = TypeTable::fixture();
    let mut graph = Kernel::default();
    let nested = types.array(Ty::NUMBER);
    let item = types.array(nested);
    let inputs = [(); 2].map(|_| Value {
        ty: item,
        origin: Provenance::Object(graph.object()),
    });
    let slot = graph.slot();
    assert_eq!(graph.read(slot, owner(), &types), Evidence::Pending);
    let impossible = Value::scalar(Ty::NEVER);
    graph.add(slot, impossible);
    assert_eq!(graph.read(slot, owner(), &types), Evidence::One(impossible));
    for _ in 0..2 {
        graph.add(slot, impossible);
        for value in inputs {
            graph.add(slot, value);
        }
        assert_eq!(graph.values(slot), [impossible, inputs[0], inputs[1]]);
    }
}

#[test]
fn list_validation_uses_the_returned_alias_after_wrapper_writes() {
    use super::root::Conversion;
    let mut resolve = wit_parser::Resolve::default();
    let pkg = resolve
        .push_str(
            "lists.wit",
            r#"
        package test:lists;
        world lists {
            export run: func(a: list<f64>, b: list<string>) -> list<f64>;
        }
    "#,
        )
        .unwrap();
    let world = resolve.packages[pkg].worlds["lists"];
    let mut wit = perry_input::wit::WorldTypes::default();
    wit.merge_types_from(&resolve, world);
    for (from, to, rhs, direct) in [
        ("a", "alias", "+src[0]", true),
        // Copying slot zero of an empty array back to itself inserts undefined.
        ("a", "alias", "src[0]", false),
        ("b", "alias", "src[0]", false),
        ("alias", "b", "src[0]", true),
    ] {
        let src = format!(
            r#"
            function copy(dst: any[], src: any[]) {{ dst[0] = {rhs}; }}
            function via(src: any[], dst: any[]) {{ copy(dst, src); }}
            export function run(a: number[], b: string[]) {{
                const alias = a;
                via({from}, {to});
                return a;
            }}
        "#
        );
        let files = Default::default();
        let input =
            perry_input::prepare(&src, "lists.ts", &files, &wit, Some((&resolve, world))).unwrap();
        let ctx = Context::new();
        let mut types = TypeTable::new(&ctx);
        let list = types.array(Ty::NUMBER);
        let mut program = Program::new(&ctx, &input.source.bodies, &mut types);
        let mut graph = Kernel::default();
        let roots = program
            .seed(&mut graph.frames, input.exports, &input.source.resources)
            .unwrap();
        let image = program.inspect(&mut graph).unwrap().unwrap();
        let results = &image.plans;
        assert_eq!(roots.len(), 1);
        assert_eq!(results.len(), 5);
        let out = &results[1];
        assert_eq!(out.result.route, Route::Validate(list));
        let (wire, _) = out.boundary.as_ref().unwrap();
        assert_eq!(wire.params.len(), 2);
        assert_eq!(
            wire.result,
            perry_mir::SignatureType::NumberArray.canonical(&ctx)
        );
        assert_eq!(wire.params[0], wire.result);
        assert_ne!(wire.params[1], wire.result);
        for (i, input) in [list, program.types.array(Ty::STRING)]
            .into_iter()
            .enumerate()
        {
            let at = out.owner.local(i as u32);
            let cast = out.crossing(Wire::Parameter(i)).unwrap();
            assert_eq!(cast.value, at);
            assert_eq!(cast.port, Wire::Parameter(i));
            assert_eq!(cast.contract, input);
            assert_eq!(cast.source, wire.params[i]);
            assert_eq!(cast.target, out.registers[i].site.storage);
        }
        assert!(out.crossing(Wire::Parameter(wire.params.len())).is_none());
        let reply = out.crossing(Wire::Result).unwrap();
        assert_eq!(
            reply.value,
            out.owner.resolve(crate::engine::relation::Place::Result)
        );
        assert_eq!(reply.contract, list);
        assert_eq!(reply.source, out.result.storage);
        assert_eq!(reply.target, wire.result);
        assert_eq!(
            out.result.storage,
            if direct {
                perry_mir::SignatureType::NumberArray.canonical(&ctx)
            } else {
                perry_mir::SignatureType::Json.canonical(&ctx)
            }
        );
        assert_eq!(
            matches!(out.boundary, Some((_, Conversion::Identity))),
            direct,
            "{from} -> {to} via {rhs}"
        );
    }
}

#[test]
fn literal_storage_follows_the_writes_on_each_returned_object() {
    use perry_mir::{RecordType, SignatureType};
    let mut resolve = wit_parser::Resolve::default();
    let pkg = resolve
        .push_str(
            "rows.wit",
            r#"
        package test:rows;
        world rows {
            record row { name: string }
            record box { inner: row, other: row, repeated: list<row>, mixed: list<row> }
            export direct: func() -> row;
            export changed: func() -> row;
            export untouched: func() -> row;
            export gone: func() -> row;
            export set: func() -> row;
            export numbers: func() -> list<f64>;
            export nested: func() -> box;
            export copied: func() -> row;
            export counted: func() -> list<f64>;
            export reassigned: func() -> list<f64>;
            export observed: func() -> list<f64>;
            export open: func(n: f64) -> list<f64>;
            export lookup: func(n: f64) -> option<row>;
        }
    "#,
        )
        .unwrap();
    let world = resolve.packages[pkg].worlds["rows"];
    let mut wit = perry_input::wit::WorldTypes::default();
    wit.merge_types_from(&resolve, world);
    let src = r#"
        function make() { return { name: 'one' }; }
        export function nested() {
            const inner = make(), other = make();
            change(other);
            return { inner, other, repeated: [inner, inner], mixed: [inner, other] };
        }
        function change(p: any) { p.name = 1; }
        export function direct() { return make(); }
        export function lookup(n: number) { return [make()][n]; }
        export function changed() { const r = make(); change(r); return r; }
        export function untouched() { const r = make(); change(make()); return r; }
        export function gone() { const r: any = make(); delete r.name; return r; }
        export function copied() { return { name: gone().name }; }
        export function set() { const r: any = make(); r.name = undefined; return r; }
        export function numbers() { const a = [1.5, 2.5]; const b = a; b[1] = 3.5; return a; }
        export function counted() {
            const a: number[] = [];
            for (let i=0; i<4; i++) a[i]=i;
            for (let i=0; i<a.length; ++i) a[i]=a[i]+1;
            return a;
        }
        export function reassigned() {
            const a: number[] = [];
            for (let i=0; i<4; i++) { i=-1; a[i]=1; break; }
            return a;
        }
        export function observed() {
            const a: number[] = [];
            for (let i=0; i<4; i++) { const set=()=>i=-1; set(); a[i]=1; break; }
            return a;
        }
        export function open(n: number) {
            const a: number[] = [];
            for (let i=0; i<n; i++) a[i]=i;
            return a;
        }
    "#;
    let options = Default::default();
    let input =
        perry_input::prepare(src, "rows.ts", &options, &wit, Some((&resolve, world))).unwrap();
    let ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let mut program = Program::new(&ctx, &input.source.bodies, &mut types);
    let mut graph = Kernel::default();
    let roots = program
        .seed(&mut graph.frames, input.exports, &input.source.resources)
        .unwrap();
    let image = program.inspect(&mut graph).unwrap().unwrap();
    let frames = &image.plans;
    assert_eq!(roots.len(), 13);
    let direct = frames[1].result.storage;
    let maybe = frames[13].result.storage;
    assert!(perry_mir::admits_undefined(&ctx, maybe));
    assert_eq!(perry_mir::present_type(&ctx, maybe), direct);
    let row = perry_mir::typed::<RecordType>(&ctx, direct).expect("a single required field");
    assert_eq!(
        row.deref(&ctx).fields().unwrap(),
        [("name".to_string(), SignatureType::String.canonical(&ctx))]
    );
    assert_ne!(frames[2].result.storage, direct);
    assert_eq!(frames[3].result.storage, direct);
    let general = SignatureType::Json.canonical(&ctx);
    assert_eq!(frames[4].result.storage, general);
    assert!(perry_mir::typed::<RecordType>(&ctx, frames[5].result.storage).is_some());
    assert_ne!(frames[5].result.storage, direct);
    assert_eq!(
        frames[6].result.storage,
        SignatureType::NumberArray.canonical(&ctx)
    );
    let wrap = perry_mir::typed::<RecordType>(&ctx, frames[7].result.storage).expect("record");
    let field = |key| wrap.deref(&ctx).field(key).unwrap().1;
    let item = |key| {
        perry_mir::typed::<perry_mir::ArrayType>(&ctx, field(key))
            .unwrap()
            .deref(&ctx)
            .element()
    };
    assert_eq!(field("inner"), direct);
    assert_eq!(field("other"), frames[2].result.storage);
    assert_eq!(item("repeated"), direct);
    assert_eq!(item("mixed"), general);
    assert_eq!(frames[8].result.storage, frames[5].result.storage);
    assert_eq!(frames[9].result.storage, frames[6].result.storage);
    for f in &frames[10..=12] {
        assert_eq!(f.result.storage, general);
    }
    for (i, p) in frames.iter().enumerate().take(roots.len() + 1).skip(1) {
        assert!(matches!(p.result.route, Route::Validate(_)));
        assert!(
            p.result.value == InstanceId(i as u32).resolve(crate::engine::relation::Place::Result)
        );
    }
}

#[test]
fn named_wit_inputs_agree_with_returns_and_preserve_absence() {
    use super::root::Conversion;
    use crate::engine::types::Access;
    let mut resolve = wit_parser::Resolve::default();
    let pkg = resolve
        .push_str(
            "entries.wit",
            r#"
        package test:entries;
        world entries {
            record person { first-name: option<string> }
            record envelope { inner: person }
            export same: func(x: person) -> person;
            export read: func(x: person) -> option<string>;
            export mutate: func(x: person) -> person;
            export position: func(x: tuple<f64,string>) -> tuple<f64,string>;
            export nested: func(x: envelope) -> envelope;
            export unchanged: func(x: envelope) -> envelope;
            export publish: func(x: person) -> person;
            export consume: func() -> person;
        }
    "#,
        )
        .unwrap();
    let world = resolve.packages[pkg].worlds["entries"];
    let mut wit = perry_input::wit::WorldTypes::default();
    wit.merge_types_from(&resolve, world);
    let src = r#"
        export function same(x: any) { return x; }
        function key(){return 'firstName'}
        function declared(x: number) {
            const r = same(x);
            r.unknown;
            'firstName' in r;
            key() in same(r);
            return r.firstName;
        }
        export function read(x: any) { return declared(x); }
        function change(p: any) { p.firstName = 1; }
        export function mutate(x: any) { change(same(x)); return x; }
        export function position(x: any) { x[0] = x[1]; return x; }
        export function nested(x: any) { change(x.inner); return x; }
        export function unchanged(x: any) { return x; }
        let current: any;
        function readCurrent() { return current; }
        export function publish(x: any) { current = x; return x; }
        export function consume() { return readCurrent(); }
    "#;
    let files = Default::default();
    let input =
        perry_input::prepare(src, "entries.ts", &files, &wit, Some((&resolve, world))).unwrap();
    let ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let mut program = Program::new(&ctx, &input.source.bodies, &mut types);
    let mut graph = Kernel::default();
    let roots = program
        .seed(&mut graph.frames, input.exports, &input.source.resources)
        .unwrap();
    let image = program.inspect(&mut graph).unwrap().unwrap();
    let results = &image.plans;
    assert_eq!(roots.len(), 8);
    let [published, consumed] = [7, 8].map(|i| {
        graph
            .values(InstanceId(i).resolve(crate::engine::relation::Place::Result))
            .into_iter()
            .filter_map(|v| v.identity())
            .collect::<Vec<_>>()
    });
    assert!(matches!(published.as_slice(), [member::Object::Local(_)]));
    assert_eq!(consumed, published);
    assert!(matches!(
        results[6].boundary,
        Some((_, Conversion::Identity))
    ));
    for changed in &results[3..=5] {
        assert_eq!(
            changed.result.storage,
            perry_mir::SignatureType::Json.canonical(&ctx)
        );
        assert_eq!(changed.registers[0].site.storage, changed.result.storage);
        assert!(matches!(changed.result.route, Route::Validate(_)));
        assert!(matches!(changed.boundary, Some((_, Conversion::Adapt))));
    }
    let record = &results[1];
    let (signature, Conversion::Identity) = record.boundary.as_ref().unwrap() else {
        panic!()
    };
    assert_eq!(signature.params, [signature.result]);
    assert_eq!(signature.result, record.result.storage);
    assert_eq!(
        results[3].boundary.as_ref().unwrap().0.params,
        signature.params
    );
    assert_eq!(
        results[3].boundary.as_ref().unwrap().0.result,
        signature.result
    );
    for plan in [record, &results[3]] {
        let input = plan.crossing(Wire::Parameter(0)).unwrap();
        let reply = plan.crossing(Wire::Result).unwrap();
        assert_eq!(input.source, signature.result);
        assert_eq!(input.target, plan.registers[0].site.storage);
        assert_eq!(reply.source, plan.result.storage);
        assert_eq!(reply.target, signature.result);
    }
    assert_ne!(results[3].result.storage, signature.result);
    let Access::Validate(ty) = record.registers[0].site.access else {
        panic!()
    };
    assert_eq!(record.result.route, Route::Validate(ty));
    let declared = results
        .iter()
        .position(|f| {
            let id = f.template;
            program
                .index
                .pending(id.index())
                .is_some_and(|f| f.name == "declared")
        })
        .unwrap();
    let argument = &results[declared].registers[0];
    assert_eq!(argument.site.access, Access::Guard(Ty::NUMBER));
    assert_eq!(argument.site.storage, record.result.storage);
    for (i, expected) in [(1, Route::Native), (3, Route::General)] {
        let adapter = &program.code[image.body(InstanceId(i as u32)).template.index()];
        let field = adapter
            .effects
            .iter()
            .find_map(|effect| match effect {
                body::Effect::Access(m) => Some(*m),
                _ => None,
            })
            .unwrap();
        let write = results[i].member(program.types, field);
        assert!(
            matches!(write.command.value,member::Reference{receiver:object,edit:member::Edit::Data(member::Port::Write(_)),..} if object==InstanceId(i as u32).local(field.receiver))
        );
        assert_eq!(write.command.route, expected);
    }
    let dispatch = transfer::Emission {
        frames: &image,
        types: program.types,
        code: &program.code,
    };
    let mut stream = issue::Instructions::new(dispatch, results[declared].owner);
    let mut calls = Vec::new();
    let mut reads = Vec::new();
    while let Some((_, op)) = stream.next() {
        match op {
            body::Effect::Access(m) => reads.push(m),
            body::Effect::Invoke(invocation) => {
                let (call, target) = (invocation.call.site, invocation.callee.owner);
                assert_eq!(image.body(target).template, invocation.call.template);
                calls.push((
                    program.index.view(invocation.call.template).name,
                    results[declared].owner.local(call.result),
                ));
            }
            _ => {}
        }
    }
    let [("same", _), ("key", k), ("same", r)] = calls.as_slice() else {
        panic!("the key must run once before its receiver")
    };
    let [missing, has, computed, get] = reads.as_slice() else {
        panic!("missing property operation")
    };
    assert_eq!(has.command.route, Route::Native);
    assert!(matches!(has.command.value.edit, member::Edit::Has(_)));
    assert_eq!(has.command.value.key, get.command.value.key);
    assert!(matches!(computed.command.value.edit, member::Edit::Has(_)));
    assert_eq!(computed.command.value.base, *r);
    assert_eq!(computed.command.value.key, member::Key::Computed(*k));
    assert_eq!(computed.command.route, Route::General);
    assert_eq!(missing.command.storage, get.command.storage);
    assert_eq!(missing.command.route, Route::General);
    assert!(matches!(
        get.command.value,
        member::Reference {
            edit: member::Edit::Data(member::Port::Read(_)),
            key: member::Key::Fixed(property::Property::Field(_)),
            ..
        }
    ));
    assert_eq!(get.command.route, Route::Native);
    let read = &results[2];
    let optional = program.types.union(&[Ty::NULL, Ty::STRING]);
    assert_eq!(read.result.route, Route::Validate(optional));
    let text = perry_mir::SignatureType::NullString.canonical(&ctx);
    assert_eq!(read.result.storage, text);
    let row = perry_mir::typed::<perry_mir::RecordType>(&ctx, record.result.storage).unwrap();
    assert_eq!(
        row.deref(&ctx).fields().unwrap(),
        [("firstName".to_owned(), text)]
    );

    // The second envelope's nested write arrives after its identity plan.
    let envelope = InstanceId(6);
    let nested = graph.values(envelope.local(1));
    let Provenance::Object(inner) = nested[0].origin else {
        panic!()
    };
    let key = property::Property::Field(program.types.intern_name("firstName"));
    let number = graph.slot();
    graph.agenda.push(fact::Fact::Publish(
        number,
        fact::Datum::Value(Value::scalar(Ty::NUMBER)),
    ));
    graph.data(program.types, inner, key, member::Port::Write(number));
    let offers = graph.rows.offers;
    graph.data(program.types, inner, key, member::Port::Write(number));
    assert_eq!(graph.rows.offers, offers);
    let dispatch = agenda::Dispatch {
        frames: &graph.frames,
        types: program.types,
        code: &program.code,
    };
    let updated = graph
        .rows
        .plan(
            &dispatch,
            crate::engine::layout::Layouts::new(&ctx),
            roots.len() + 1,
            Vec::new(),
        )
        .unwrap()
        .plans;
    assert!(matches!(
        updated[envelope.index()].boundary,
        Some((_, Conversion::Adapt))
    ));
    assert!(matches!(
        updated[1].boundary,
        Some((_, Conversion::Identity))
    ));
    let after = perry_mir::typed::<perry_mir::RecordType>(&ctx, updated[1].result.storage).unwrap();
    assert_eq!(
        after.deref(&ctx).fields().unwrap(),
        row.deref(&ctx).fields().unwrap()
    );
    assert_eq!(
        updated[1].result.storage,
        updated[1].boundary.as_ref().unwrap().0.result
    );
}

#[test]
fn captured_bindings_follow_observers_across_calls_and_iterations() {
    use perry_mir::capture::{Mode, Scope};
    let text = r#"
    function values() {
        const a:(()=>number)[]=[];
        for (let i=0;i<3;i++) { a.push(()=>i); if(i===1)continue; }
        return a;
    }
    function two() {
        const f:(()=>number)[]=[];
        for (let i=0, j=10;i<3;i++) {
            const inc=()=>++j;
            const read=()=>i*10+j;
            inc(); f.push(read);
        }
        return f;
    }
    function outer() {
        const a:(()=>number)[]=[];
        for (let i=0;i<3;i++) { a.push(()=>i); for(;i<2;i++){} }
        return a;
    }
    function hoisted() { const read=()=>n; var n=2; return read(); }
    function repeated() {
        const a:(()=>number)[]=[];
        for (let i=0;i<3;i++) { var n=i; a.push(()=>n); }
        return a;
    }
    function pair(exported:boolean) {
        let n=1;
        const inc=()=>++n, read=()=>n;
        if(exported) return {inc,read};
        inc(); return read();
    }
    function local() { let n=1; const inc=()=>++n, read=()=>n; inc(); return read(); }
    function later() { let n=1; const read=()=>n; n=4; return read; }
    function ref() { const p={n:0}; return ()=>{p.n=2;return p.n;}; }
    function loop() {
        const a:(()=>number)[]=[];
        for (let i=0;i<5;i++) {
            const inc=()=>++i, read=()=>i;
            a.push(read); inc(); if(i===3)continue;
        }
        return a;
    }
    function early() { const read=()=>x; let x=2; return read; }
    function child() { let n=0; return ()=>()=>n++; }
    function given() { let n=0; const f=()=>++n; throw {f}; }
    function install(dst:any){
        let n=0;
        dst.inc=()=>++n;
        dst.read=()=>n;
    }
    function publish(dst:any, flag:boolean) {
        let n=1;
        dst.inc=()=>++n;
        dst.read=()=>n;
        if(flag) return dst;
        return n;
    }
    const box={};install(box);publish({},false);
    two();values();outer();repeated();hoisted();pair(true);local();later();ref();loop();early();child();given();
    "#;
    let files = Default::default();
    let input =
        perry_input::prepare(text, "bindings.ts", &files, &Default::default(), None).unwrap();
    let ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let mut program = Program::new(&ctx, &input.source.bodies, &mut types);
    let mut graph = Kernel::default();
    program.enter(&mut graph.frames, TemplateId::INIT).unwrap();
    let image = program.inspect(&mut graph).unwrap().unwrap();
    let frames = &image.plans;
    let find = |name: &str| {
        let i = frames
            .iter()
            .position(|f| program.index.view(f.template).name == name)
            .unwrap();
        let body = &program.code[frames[i].template.index()];
        assert_eq!(frames[i].captures.len(), 1, "{name}");
        let c = frames[i].captures[0];
        let b = &body.bindings[0];
        assert_eq!(c.slot, b.slot);
        (c, b)
    };
    let index = frames
        .iter()
        .position(|f| program.index.view(f.template).name == "two")
        .unwrap();
    let [i, j] = frames[index].captures.as_slice() else {
        panic!("both loop bindings must be visible")
    };
    assert_eq!(
        (i.scope, j.scope),
        (Scope::Iteration(i.slot), Scope::Iteration(i.slot))
    );
    assert_eq!((i.mode, j.mode), (Mode::Snapshot, Mode::Shared));
    let (pair, bindings) = find("pair");
    assert_eq!(find("hoisted").0.mode, Mode::Frame);
    let (iterated, _) = find("repeated");
    assert_eq!(
        (iterated.scope, iterated.mode),
        (Scope::Activation, Mode::Shared)
    );
    assert!(bindings.observers[0].uses.writes);
    assert!(bindings.observers[1].uses.reads && !bindings.observers[1].uses.writes);
    assert_eq!(pair.mode, Mode::OnEscape);
    assert_eq!(find("local").0.mode, Mode::Frame);
    assert!(matches!(find("later").0.mode, Mode::Owner(_)));
    assert_eq!(find("ref").0.mode, Mode::Snapshot);
    let (counter, _) = find("loop");
    assert_eq!(counter.scope, Scope::Iteration(counter.slot));
    let (values, _) = find("values");
    assert_eq!(
        (values.scope, values.mode),
        (Scope::Iteration(values.slot), Mode::Snapshot)
    );
    assert_eq!(find("outer").0.mode, Mode::Shared);
    assert_eq!(counter.mode, Mode::Shared);

    let dispatch = transfer::Emission {
        frames: &image,
        types: program.types,
        code: &program.code,
    };
    let frame = |name: &str| {
        frames
            .iter()
            .find(|f| program.index.view(f.template).name == name)
            .unwrap()
    };
    let mut steps = issue::Instructions::new(dispatch, frame("loop").owner);
    let mut order = Vec::new();
    while let Some((_, instruction)) = steps.next() {
        use body::{Branch, Effect};
        match instruction {
            Effect::Control(branch) if branch.carry(counter, false).is_some() => {
                order.push("carry")
            }
            Effect::Control(Branch::Continue(_)) => order.push("continue"),
            Effect::Invoke(invocation) => {
                let target = invocation.callee.owner;
                assert_eq!(image.body(target).template, invocation.call.template);
                order.push("increment");
            }
            Effect::Compute(c, _)
                if matches!(c.expression, super::arithmetic::Expression::Update(..)) =>
            {
                order.push("step")
            }
            _ => {}
        }
    }
    assert_eq!(order, ["carry", "increment", "continue", "carry", "step"]);
    let mut steps = issue::Instructions::new(dispatch, frame("two").owner);
    let mut carried = Vec::new();
    while let Some((_, op)) = steps.next() {
        let body::Effect::Control(branch) = op else {
            continue;
        };
        carried.extend(
            [*i, *j]
                .into_iter()
                .filter_map(|c| branch.carry(c, false))
                .map(|inst| inst.slot),
        );
    }
    assert_eq!(carried, [i.slot, j.slot, i.slot, j.slot]);
    assert!(!find("early").1.initialized);
    assert_ne!(find("early").0.mode, Mode::Snapshot);
    assert_eq!(find("child").0.mode, Mode::Shared);
    assert!(matches!(find("given").0.mode, Mode::Owner(_)));
    assert_eq!(find("install").0.mode, Mode::Shared);
    assert_eq!(find("publish").0.mode, Mode::Shared);

    let property = property::Selector::Member(property::Part::Data, property::Property::Any);
    let mut changed = Vec::new();
    for name in ["local", "pair"] {
        let i = frames
            .iter()
            .position(|f| program.index.view(f.template).name == name)
            .unwrap();
        let owner = frames[i].owner;
        let summary = &program.code[image.body(owner).template.index()];
        let observer = summary.bindings[0].observers[1];
        let body::Effect::Allocate(read, _) = summary.effects[observer.allocation as usize] else {
            panic!()
        };
        let owner = InstanceId(
            *image
                .groups
                .iter()
                .find(|(_, ids)| ids.as_slice().contains(&owner))
                .unwrap()
                .0,
        );
        let retained = member::Port::Write(owner.local(read));
        graph.access(program.types, member::Object::Exposed, property, retained);
        let count = graph.rows.accesses().count();
        graph.access(program.types, member::Object::Exposed, property, retained);
        assert_eq!(graph.rows.accesses().count(), count);
        changed.push(i);
    }
    let dispatch = agenda::Dispatch {
        frames: &graph.frames,
        types: program.types,
        code: &program.code,
    };
    let layouts = crate::engine::layout::Layouts::new(&ctx);
    let updated = graph
        .rows
        .plan(&dispatch, layouts, 1, Vec::new())
        .unwrap()
        .plans;
    for (i, (a, b)) in frames.iter().zip(&updated).enumerate() {
        if changed.contains(&i) {
            assert_eq!(b.captures[0].mode, Mode::Shared);
        } else {
            assert_eq!(a.captures, b.captures);
        }
    }
}

#[test]
fn recursive_records_share_forward_handles_only_with_their_own_aliases() {
    use crate::engine::{layout::Layouts, relation::Place};
    use member::{Key, Port};
    use perry_mir::{ArrayType, RecordType, typed};
    use property::Property;
    let ctx = Context::new();
    let mut t = TypeTable::new(&ctx);
    let next = t.property("next", Ty::OPEN, false);
    let node = t.record_literal(&[next]);
    let list = t.list_literal();
    let mut code = body::Summary::default();
    let a = code.fresh(node);
    let b = code.fresh(node);
    let c = code.fresh(node);
    let links = code.fresh(list);
    let looped = code.fresh(list);
    for (x, y) in [(a, b), (b, a), (c, links)] {
        code.member(x, Key::Fixed(Property::Field(next.name)), Port::Write(y));
    }
    for (x, y) in [(links, c), (looped, looped)] {
        code.member(x, Key::Fixed(Property::Item(0)), Port::Write(y));
    }
    code.effects.push(body::Effect::Copy(b, Place::Result));
    let mut k = Kernel::default();
    k.frames.allocate(TemplateId::INIT);
    let image = k
        .close(&[code], &t, &[0], Layouts::new(&ctx))
        .unwrap()
        .unwrap();
    let frames = &image.plans;
    let ty = |i: u32| frames[0].registers[i as usize].site.storage;
    let field = |i| {
        typed::<RecordType>(&ctx, ty(i))
            .unwrap()
            .deref(&ctx)
            .field("next")
            .unwrap()
            .1
    };
    let element = |i| {
        typed::<ArrayType>(&ctx, ty(i))
            .unwrap()
            .deref(&ctx)
            .element()
    };
    assert_eq!(field(a), ty(b));
    assert_eq!(field(b), ty(a));
    assert_eq!(field(c), ty(links));
    assert_eq!(element(links), ty(c));
    assert_ne!(ty(c), ty(a));
    assert_eq!(frames[0].result.storage, ty(b));
    assert_eq!(element(looped), t.dynamic());
}

#[test]
fn return_assignments_keep_tags_and_absence_through_the_mir_handoff() {
    use crate::engine::relation::Place;
    use perry_mir::movement::{Machine, Operation, OptionalMap, Payload, Write};
    struct Sink<'a>(&'a Context);
    impl Machine for Sink<'_> {
        type Table = Context;
    }
    impl Write for Sink<'_> {
        type Value = Vec<Operation>;
        fn layouts(&self) -> &Context {
            self.0
        }
        fn apply(&mut self, op: Operation, mut trace: Self::Value) -> Self::Value {
            trace.push(op);
            trace
        }
    }
    use pliron::r#type::TypeHandle;
    struct Observe;
    impl issue::CallWriter for Observe {
        type Value = (InstanceId, TypeHandle);
        type Context = Context;

        fn call(self, _: &mut Context, target: InstanceId, ty: TypeHandle) -> Self::Value {
            (target, ty)
        }
        fn start(self, _: &mut Context, _: InstanceId, _: TypeHandle) -> Self::Value {
            panic!("synchronous function started a task")
        }
    }

    let text = r#"
    function choose(x: boolean, y: boolean) {
        if (x) return 7;
        if (y) return "a";
        return undefined;
    }
    function numeric(x: boolean) {
        if (x) return 7;
        return 2.5;
    }
    function take(a:number,b:number,c:number,d:number,e:number){return d;}
    function supply(xs:number[]){
        return take(1,...xs,4,...xs);
    }
    supply([2,3]);
    choose(true, false); numeric(false);
    "#;
    let options = Default::default();
    let input =
        perry_input::prepare(text, "moves.ts", &options, &Default::default(), None).unwrap();
    let mut ctx = Context::new();
    let mut types = TypeTable::new(&ctx);
    let mut program = Program::new(&ctx, &input.source.bodies, &mut types);
    let mut graph = Kernel::default();
    program.enter(&mut graph.frames, TemplateId::INIT).unwrap();
    let image = program.inspect(&mut graph).unwrap().unwrap();
    let Program { index, code, .. } = program;
    let frames = &image.plans;
    let dispatch = transfer::Emission {
        frames: &image,
        types: &types,
        code: &code,
    };
    let source = frames
        .iter()
        .find(|f| index.view(f.template).name == "supply")
        .unwrap();
    let mut args = issue::Instructions::new(dispatch, source.owner);
    let mut group = vec![];
    let mut calls = 0;
    while let Some((_, op)) = args.next() {
        use super::member::Edit;
        use body::Effect;
        match op {
            Effect::Access(m) => {
                if let Edit::Sequence(step, _) = m.command.value.edit {
                    group.push((step, m.command.value.base.0.1));
                }
            }
            Effect::Invoke(inv) => {
                let tail = inv.call.site.spread.unwrap();
                use perry_mir::site::{
                    Extent,
                    Sequence::{Append, Each},
                };
                assert!(
                    matches!(group.as_slice(),[(Each(Extent::Live),_), (Append,a), (Append,b), (Each(Extent::Live),_), (Append,c)] if [*a,*b,*c]==[tail;3])
                );
                assert_eq!(inv.call.arity(), 5);
                use issue::Argument;
                assert!(
                    matches!(inv.argument(0),Argument::Value(r,_) if r==inv.call.site.arguments[0])
                );
                assert!(matches!(inv.argument(3),Argument::Spread(r,2,_) if r==tail));
                for i in 0..inv.call.arity() {
                    let dest = match inv.argument(i) {
                        Argument::Value(_, a) | Argument::Spread(_, _, a) => a,
                        Argument::Omitted(..) => panic!("missing operand {i}"),
                    };
                    assert_eq!(dest.movement.target, inv.callee.registers[i].site.storage);
                    let (at, _) = dest
                        .deliver(Sink(&ctx), Vec::new(), types.registers())
                        .expect("unrepresentable input");
                    assert_eq!(at, Place::Local(i as u32));
                }
                let (term, reply) = inv.receive(Observe, &mut ctx);
                assert_eq!(term, (inv.callee.owner, inv.callee.result.storage));
                let reply = reply.expect("helper returns a value");
                assert_eq!(reply.place, Place::Local(inv.call.site.result));
                assert_eq!(reply.movement.source, inv.callee.result.storage);
                assert!(
                    reply
                        .deliver(Sink(&ctx), Vec::new(), types.registers())
                        .is_some()
                );
                calls += 1;
            }
            _ => {}
        }
    }
    assert_eq!(calls, 1);
    let returned = |name: &str| {
        let i = frames
            .iter()
            .position(|f| index.view(f.template).name == name)
            .unwrap();
        let frame = &frames[i];
        let mut steps = issue::Instructions::new(dispatch, frame.owner);
        let mut returned = Vec::new();
        while let Some((_, instruction)) = steps.next() {
            if let body::Effect::Copy(r, assignment) = instruction
                && assignment.place == Place::Result
            {
                assert_eq!(
                    assignment.movement.source,
                    frame.registers[r as usize].site.storage
                );
                assert_eq!(assignment.movement.target, frame.result.storage);
                returned.push(
                    assignment
                        .deliver(Sink(&ctx), Vec::new(), types.registers())
                        .unwrap()
                        .1,
                );
            }
        }
        returned
    };
    use Operation::{Apply, Map, Wrap};
    let choice = returned("choose");
    let traces = choice.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let [
        [
            Apply(Payload::Number, n),
            Apply(Payload::Inject { case: a, .. }, p),
            Wrap(t),
        ],
        [Apply(Payload::Inject { case: b, .. }, q), Wrap(u)],
        [
            Map(OptionalMap {
                states: perry_mir::Absence::Undefined,
                target: h,
                payload: Payload::Empty,
                ..
            }),
        ],
    ] = traces.as_slice()
    else {
        panic!("{choice:?}")
    };
    assert_ne!(a, b);
    assert_eq!(n, &types.registers().number);
    assert_eq!(p, q);
    assert_eq!(t, u);
    assert_eq!(t, h);
    assert_eq!(
        perry_mir::absence(&ctx, *t),
        Some(perry_mir::Absence::Undefined)
    );
    let numeric = returned("numeric");
    let [a, b] = numeric.as_slice() else {
        panic!("{numeric:?}")
    };
    assert!(matches!(a.as_slice(), [Apply(Payload::Number, _)]));
    assert!(b.is_empty());
}
