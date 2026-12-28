use super::*;
#[test]
fn recursive_set_includes_each_back_edge_once() {
    for (n, stride) in [(2, 0), (4, 0), (8, 0), (16, 0), (17, 32)] {
        super::super::tests::inspect("", |s, owner| {
            let site = Site::new(owner, Operation::Recursive);
            s.facts.subscriptions.active_site = Some((owner, None));
            let edge = super::super::tests::call_edge(s, owner, 0);
            let mut sites = IdxVec::<ExprIdx, _>::default();
            let mut expected = Vec::new();
            let mut bases = Vec::new();
            let mut loads = Vec::new();
            let mut pad = 0u32;
            for _ in 0..n {
                for _ in 0..stride {
                    s.facts.input(owner, Port::Parameter(pad));
                    pad += 1;
                }
                let at = Site::new(owner, Operation::Pair(sites.push(())));
                let base = s.facts.allocation(at);
                bases.push(base);
                loads.push(Provenance::one(s.facts.intern(Origin::Load(
                    at,
                    Selector::CollectionKey,
                    base.members(),
                ))));
                expected.push(s.facts.allocation(at.allocate_at(edge, site)));
            }
            let sources = s.facts.origins.union(&loads);
            if stride > 0 {
                let Members::Set(root) = sources.members() else {
                    panic!("expected fork set");
                };
                assert!(matches!(
                    s.facts.origins.sets.node(root),
                    OriginNode::Fork(..)
                ));
            }
            for base in bases {
                for (key, value) in [
                    (Selector::CollectionKey, base),
                    (Selector::CollectionValue, sources),
                ] {
                    s.store(owner, base, key, Value::dynamic(value));
                }
            }
            let actuals = Actuals::plain(site, &[]);
            let app = s.facts.enter_application(edge, edge, actuals);
            let before = s.facts.origins.work.imports;
            let observed = s.import_origin(&app, sources);
            let count = s.facts.origins.work.imports;
            let reread = s.import_origin(&app, sources);
            let target = s.facts.origins.union(&expected);
            assert_eq!((observed, reread), (target, target));
            assert_eq!(
                s.facts.origins.work.imports, count,
                "replayed stable members"
            );
            // Each load imports its base, that base's key and a pending back edge.
            assert!(count - before <= 4 * n, "restarted a suspended set");
            s.facts.origins.substitutions.leave(app);

            if stride > 0 {
                // Identity-mapped Fork sets return unchanged without interning new sets.
                let params: Vec<_> = (0..pad)
                    .map(|i| s.facts.input(owner, Port::Parameter(i)))
                    .collect();
                let args: Vec<_> = params.iter().copied().map(Value::dynamic).collect();
                let identity = s.facts.origins.union(&params);
                let sets_before = s.facts.origins.sets.len();
                let id_app = s
                    .facts
                    .enter_application(edge, edge, Actuals::plain(site, &args));
                assert_eq!(s.import_origin(&id_app, identity), identity);
                assert_eq!(s.facts.origins.sets.len(), sets_before);
                s.facts.origins.substitutions.leave(id_app);
            }
        });
    }
}

#[test]
fn allocation_transfers_follow_new_slots_actuals_and_subscriptions() {
    super::super::tests::inspect("", |s, owner| {
        s.facts.subscriptions.active_site = Some((owner, None));
        let site = Site::new(owner, Operation::Recursive);
        let edge = super::super::tests::call_edge(s, owner, 0);
        let [formal, first, second] = [0, 1, 2].map(|i| s.facts.input(owner, Port::Parameter(i)));
        let base = s.facts.allocation(site);
        let apply = |s: &mut Solver<'_, '_>, arg| {
            let args = [Value::dynamic(arg)];
            let app = s
                .facts
                .enter_application(edge, edge, Actuals::plain(site, &args));
            let mapped = s.import_origin(&app, base);
            s.facts.origins.substitutions.leave(app);
            let Provenance::Known(Members::One(id)) = mapped else {
                panic!()
            };
            id
        };
        for i in 0..16 {
            s.store(
                owner,
                base,
                Member(Data, Property::Item(i)),
                Value::dynamic(formal),
            );
            apply(s, first);
            apply(s, first);
            let transfers = &s.facts.origins.scopes[owner].transfers.rows;
            assert_eq!(transfers.len(), 1);
            assert_eq!(
                transfers.values().next().unwrap().slots.as_slice().len(),
                i as usize + 1
            );
        }
        let target = apply(s, second);
        let both = s.facts.origins.join(first, second);
        for i in 0..16 {
            let slot = s
                .facts
                .origins
                .lookup(target, Member(Data, Property::Item(i)))
                .unwrap();
            assert_eq!(s.facts.values[slot].origin, both);
        }
    });
}
