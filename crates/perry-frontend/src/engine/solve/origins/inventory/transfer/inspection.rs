#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires can_read(old(host),reader,members),
    ensures scope(old(host).sources().sets,kind,members,unknown).gathered(old(host),final(host),out.entries()),
))]
pub(in crate::engine::solve) fn collect_properties<H: Catalog>(
    host: &mut H,
    reader: InstanceId,
    kind: Inventory,
    members: Members,
    unknown: Option<Key>,
) -> H::Fields {
    let mut keys = H::Fields::empty();
    let mut reads = Scan::new();
    if let Some(key) = unknown {
        keys.offer(key);
    }
    let mut walk = members.walk();
    proof_decl! { let ghost mut ids=Seq::<OriginId>::empty(); let ghost q=scope(host.sources().sets,kind,members,unknown); }
    proof! {walk::identify(host.sources().sets,members,27);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant q==scope(old(host).sources().sets,kind,members,unknown),can_read(old(host),reader,members),
            q.progress(old(host),host,walk,ids,keys.entries(),q.cost(&reads,ids.len())),
        decreases walk.fuel(old(host).sources().sets),
    ))]
    loop {
        proof_decl! { let ghost a=(*host,walk,keys.entries(),q.cost(&reads,ids.len())); }
        let Some(source) = walk.next(host.sets()) else {
            proof! { q.completed(old(host),host,a.1,ids,keys.entries(),q.cost(&reads,ids.len()),walk); }
            return keys;
        };
        proof! { q.ready_for(old(host),host,a.1,ids,keys.entries(),q.cost(&reads,ids.len()),source); }
        let id = host.request_inventory(source, kind);
        proof_decl! { let ghost b=*host; }
        let (graph, readers, _) = host.network();
        let fields = graph.read(readers, reader, id);
        keys.append_keys(fields, &mut reads);
        proof! {
            q.step(old(host),&a.0,&b,host,reader,a.1,walk,ids,a.2,a.3,source,id);
            ids=ids.push(source);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>
    requires cacheable(old(host),reader,query),
    ensures inspected(final(host),reader,query,out),
))]
pub(in crate::engine::solve) fn inspect<H: Catalog>(
    host: &mut H,
    reader: InstanceId,
    query: Query,
) -> <H::Pool as AnswerPool>::Span {
    let (_, readers, _) = host.network();
    let cached = readers.read_cache(reader).cached(query);
    proof! { old(host).subscriptions().kept(host.subscriptions()); }
    if let Some(span) = cached {
        proof! {assert(archive(host).entry(query).is_some());}
        return span;
    }

    let inputs = host.inventory_sources(reader, query);
    proof_decl! { let ghost prepared=*host; }
    let keys = collect_properties(host, reader, query.1, inputs.0, inputs.1);
    proof_decl! { let ghost collected=*host; }
    proof! {
        gathered_answer(old(host),&prepared,host,reader,query,inputs,keys.entries());
        if archive(host).vacant() {archive(host).cleared(archive(old(host)));}
    }
    let (_, readers, _) = host.network();
    let span = readers.read_cache(reader).remember(query, keys);
    proof! { remember_answer(old(host),&collected,host,reader,query,keys.entries(),span); }
    span
}
