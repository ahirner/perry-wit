//! Application imports use the same checked canonical values as component exports.
use crate::world::Compiler::MemoryChecked;
use anyhow::Result;
use wasmtime::{
    Engine, Store,
    component::{Component, ComponentType, Lift, Linker, Lower},
};

use crate::engine::async_engine;

#[derive(ComponentType, Lift, Lower, Debug, PartialEq)]
#[component(record)]
struct Packet {
    label: String,
    bytes: Vec<u8>,
    values: Vec<f64>,
}

#[derive(ComponentType, Lift, Debug, Default, PartialEq)]
#[component(record)]
struct Gaps {
    text: Option<String>,
    number: Option<f64>,
    flag: Option<bool>,
    bytes: Option<Vec<u8>>,
    packet: Option<Packet>,
}

#[derive(ComponentType, Lift, Debug, PartialEq)]
#[component(record)]
struct CompletionError {
    name: String,
    message: String,
}

#[test]
fn typed_imports_preserve_results_bytes_and_module_initialization() -> Result<()> {
    let bytes = MemoryChecked.component(
        r#"
        package test:imports;
        interface service {
            record packet { label: string, bytes: list<u8>, values: list<f64> }
            initialize: func() -> u32;
            exchange: func(input: packet) -> result<packet, string>;
            wide: func(value: s64) -> s64;
            observe: func(value: string);
            record gaps { text: option<string>, number: option<f64>, flag: option<bool>, bytes: option<list<u8>>, packet: option<packet> }
            omit: func(flat: gaps, stored: list<gaps>);
        }
        world app {
            import service;
            export guards: func() -> result<f64>;
            export run: func(n: u32) -> result<string>;
        }
    "#,
        "app",
        "imports.ts",
        r#"
        import { initialize, exchange, wide, observe, omit } from 'test:imports/service';
        const initial = initialize();
        let effects = 0;
        const step = 1;
        class Step { amount = step; }
        const failures = probe();
        let cell: number | undefined = undefined;
        function value() { effects += new Step().amount; return 3; }
        function probe() {
            let failures = 0;
            try { const observed = cell; } catch { failures++; }
            try { cell = value(); } catch { failures++; }
            return failures;
        }
        export function guards(): number {
            const absent = cell === undefined;
            return (cell = 5, failures * 100 + effects * 10 + (absent ? 1 : 0) + cell);
        }
        export function run(n: number) {
            let text = '';
            for (let i = 0; i < n; i++) {
                const result = exchange({ label: 'hé😀', bytes: 'hé😀', values: [initial, i] });
                if (result.ok) {
                    const echoed = exchange(result.value);
                    if (echoed.ok) text = echoed.value.label + ':' + echoed.value.bytes.length;
                }
                else { text = result.error; }
            }
            const gaps = { text: null, number: null, flag: null, bytes: null, packet: null };
            omit(gaps, [gaps]);
            observe(text);
            return text + ':' + wide(9007199254740993n);
        }
    "#,
    )?;
    let engine = Engine::default();
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::<(u32, String)>::new(&engine);
    let mut host = linker.instance("test:imports/service")?;
    host.func_wrap("initialize", |mut store, (): ()| {
        store.data_mut().0 += 1;
        Ok((17u32,))
    })?;
    host.func_wrap("exchange", |_, (input,): (Packet,)| {
        assert_eq!(input.bytes, input.label.as_bytes());
        assert_eq!(input.values[0], 17.0);
        let result: Result<Packet, String> = if input.values[1] == 1.0 {
            Err("failure".into())
        } else {
            Ok(input)
        };
        Ok((result,))
    })?;
    host.func_wrap("wide", |_, (value,): (i64,)| Ok((-value,)))?;
    host.func_wrap("omit", |_, (flat, stored): (Gaps, Vec<Gaps>)| {
        assert_eq!((flat, stored), (Gaps::default(), vec![Gaps::default()]));
        Ok(())
    })?;
    host.func_wrap("observe", |mut store, (value,): (String,)| {
        store.data_mut().1 = value;
        Ok(())
    })?;
    let mut store = Store::new(&engine, (0, String::new()));
    let instance = linker.instantiate(&mut store, &component)?;
    let guards =
        instance.get_typed_func::<(), (std::result::Result<f64, ()>,)>(&mut store, "guards")?;
    assert_eq!(guards.call(&mut store, ())?.0.unwrap(), 216.0);
    assert_eq!(guards.call(&mut store, ())?.0.unwrap(), 215.0);
    let run =
        instance.get_typed_func::<(u32,), (std::result::Result<String, ()>,)>(&mut store, "run")?;
    for (n, expected) in [(2, "failure"), (1000, "hé😀:7")] {
        assert_eq!(
            run.call(&mut store, (n,))?.0.unwrap(),
            format!("{expected}:-9007199254740993")
        );
        assert_eq!(store.data().1, expected);
        assert_eq!(store.data().0, 1);
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn asynchronous_imports_overlap_and_can_be_observed_repeatedly() -> Result<()> {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    let bytes = MemoryChecked.component(
        r#"
        package test:imports;
        interface service {
            record packet { label: string, bytes: list<u8>, values: list<f64> }
            exchange: async func(input: packet) -> result<packet, string>;
            observe: async func(value: string);
        }
        world app { import service; export run: async func(n: u32) -> result<string>; }
    "#,
        "app",
        "async-imports.ts",
        r#"
        import { exchange, observe } from 'test:imports/service';
        export async function run(n: number) {
            let text = '';
            for (let i = 0; i < n; i++) {
                const left = exchange({ label: 'left', bytes: 'hé😀', values: [i, 1] });
                const right = exchange({ label: 'right', bytes: new Uint8Array([1,2,3]), values: [i, 2] });
                const a = await left;
                const again = await left;
                const b = await right;
                if (a.ok && b.ok && again.ok) {
                    const nativeLeft = exchange(a.value);
                    const nativeRight = exchange(b.value);
                    const c = await nativeLeft;
                    const d = await nativeRight;
                    if (c.ok && d.ok) text = c.value.label + d.value.label + again.value.bytes.length;
                    else throw new Error('native input failure');
                } else throw new Error('unexpected failure');
            }
            await observe(text);
            return text;
        }
    "#,
    )?;
    let engine = async_engine()?;
    let component = Component::new(&engine, bytes)?;
    struct State {
        text: String,
        limits: wasmtime::StoreLimits,
    }
    let mut linker = Linker::<State>::new(&engine);
    let started = Arc::new(AtomicUsize::new(0));
    let calls = started.clone();
    let mut host = linker.instance("test:imports/service")?;
    host.func_wrap_concurrent("exchange", move |_, (input,): (Packet,)| {
        let calls = calls.clone();
        let pair = calls.fetch_add(1, Ordering::SeqCst) / 2;
        Box::pin(async move {
            while calls.load(Ordering::SeqCst) < pair * 2 + 2 {
                tokio::task::yield_now().await;
            }
            tokio::task::yield_now().await;
            let value: Result<Packet, String> = Ok(input);
            Ok((value,))
        })
    })?;
    host.func_wrap_concurrent("observe", |store, (value,): (String,)| {
        Box::pin(async move {
            tokio::task::yield_now().await;
            store.with(|mut access| access.data_mut().text = value);
            Ok(())
        })
    })?;
    let mut store = Store::new(
        &engine,
        State {
            text: String::new(),
            limits: wasmtime::StoreLimitsBuilder::new()
                .memory_size(512 * 1024)
                .build(),
        },
    );
    store.limiter(|state| &mut state.limits);
    let instance = linker.instantiate_async(&mut store, &component).await?;
    let run =
        instance.get_typed_func::<(u32,), (std::result::Result<String, ()>,)>(&mut store, "run")?;
    let (result,) = tokio::time::timeout(
        std::time::Duration::from_secs(10),
        run.call_async(&mut store, (1000,)),
    )
    .await??;
    let result = result.expect("fixture has no escaping failure");
    assert_eq!(result, "leftright7");
    assert_eq!(store.data().text, result);
    assert_eq!(started.load(Ordering::SeqCst), 4000);
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn async_record_returns_join_local_and_imported_arrays() -> Result<()> {
    let bytes = MemoryChecked.component(
        r#"
        package test:imports;
        interface service { load: async func() -> list<string>; }
        world app { import service; export run: async func(local: bool) -> result<string, string>; }
    "#,
        "app",
        "async-record.ts",
        r#"
        import { load } from 'test:imports/service';
        interface Batch { names: string[] }
        function cached(): Batch {
            const names: string[] = ['cached'];
            return { names };
        }
        async function read(local: boolean): Promise<Batch> {
            if (local) return cached();
            const names = await load();
            return { names };
        }
        export async function run(local: boolean): Promise<string> {
            try {
                const batch = await read(local);
                return batch.names[0];
            } catch {
                return 'failed';
            }
        }
    "#,
    )?;
    let engine = async_engine()?;
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::<()>::new(&engine);
    linker
        .instance("test:imports/service")?
        .func_wrap_concurrent("load", |_, (): ()| {
            Box::pin(async { Ok((vec!["loaded".to_owned()],)) })
        })?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate_async(&mut store, &component).await?;
    let run = instance.get_typed_func::<(bool,), (Result<String, String>,)>(&mut store, "run")?;
    for (local, expected) in [(true, "cached"), (false, "loaded")] {
        let (name,) = run.call_async(&mut store, (local,)).await?;
        assert_eq!(name.as_deref(), Ok(expected));
    }
    Ok(())
}

#[derive(ComponentType, Lift, Lower, Clone, Debug, PartialEq)]
#[component(record)]
struct Entry {
    label: String,
    size: f64,
}

#[derive(ComponentType, Lift, Debug, PartialEq)]
#[component(variant)]
enum Choice {
    #[component(name = "one")]
    One(Entry),
    #[component(name = "none")]
    None,
}

#[tokio::test(flavor = "current_thread")]
async fn hosts_exchange_the_declared_layout_of_a_widened_record() -> Result<()> {
    let bytes = MemoryChecked.component(
        r#"
        package test:imports;
        interface service {
            record entry { label: string, size: f64 }
            current: func() -> entry;
            load: async func() -> entry;
            store: func(entries: list<entry>) -> f64;
            bounds: func() -> tuple<f64, f64>;
            measure: func(bounds: list<tuple<f64, f64>>) -> f64;
        }
        world app {
            import service;
            use service.{entry};
            variant choice { one(entry), none }
            export run: async func(widen: bool) -> result<string, string>;
            export entries: func(added: entry) -> result<list<entry>, string>;
            export choose: func(one: bool) -> result<choice, string>;
            export resize: func(items: u32) -> result<tuple<f64, f64>, string>;
        }
    "#,
        "app",
        "widened.ts",
        r#"
        import { bounds, current, load, measure, store } from 'test:imports/service';
        import type { Choice, Entry } from './types/world';
        function clear(entry: any) { entry.label = null; }
        const kept: Entry = { label: 'kept', size: 1 };
        export async function run(widen: boolean): Promise<string> {
            const first = current();
            const second = await load();
            const total = store([first, second, kept]);
            clear(first);
            clear(second);
            if (widen) clear(kept);
            let failure = 'none';
            try { store([kept]); } catch (error) { failure = (error as Error).name; }
            return [total, JSON.stringify([first, second]), failure].join('|');
        }
        export function entries(added: Entry): Entry[] { return [kept, added]; }
        export function choose(one: boolean): Choice {
            return one ? { tag: 'one', val: kept } : { tag: 'none' };
        }
        function extend(list: any, items: number) {
            while (list.length > items) list.pop();
            while (list.length < items) list.push(list.length);
        }
        export function resize(items: number): [number, number] {
            const local: [number, number] = [5, 6];
            const received = bounds();
            extend(local, items);
            extend(received, items);
            if (measure([local, received]) !== 26) throw new Error('measure');
            return received;
        }
    "#,
    )?;
    let engine = async_engine()?;
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::<()>::new(&engine);
    let entry = |label: &str, size| Entry {
        label: label.into(),
        size,
    };
    let mut host = linker.instance("test:imports/service")?;
    host.func_wrap("current", move |_, (): ()| Ok((entry("current", 2.0),)))?;
    host.func_wrap_concurrent("load", move |_, (): ()| {
        Box::pin(async move { Ok((entry("loaded", 3.0),)) })
    })?;
    host.func_wrap("store", |_, (entries,): (Vec<Entry>,)| {
        assert!(entries.iter().all(|entry| !entry.label.is_empty()));
        Ok((entries.iter().map(|entry| entry.size).sum::<f64>(),))
    })?;
    host.func_wrap("bounds", |_, (): ()| Ok(((7.0, 8.0),)))?;
    host.func_wrap("measure", |_, (bounds,): (Vec<(f64, f64)>,)| {
        Ok((bounds.iter().map(|(low, high)| low + high).sum::<f64>(),))
    })?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate_async(&mut store, &component).await?;
    let resize =
        instance.get_typed_func::<(u32,), (Result<(f64, f64), String>,)>(&mut store, "resize")?;
    for (items, fits) in [(2, true), (1, false), (3, false)] {
        let (bounds,) = resize.call_async(&mut store, (items,)).await?;
        assert_eq!(bounds.ok(), fits.then_some((7.0, 8.0)));
    }
    let run = instance.get_typed_func::<(bool,), (Result<String, String>,)>(&mut store, "run")?;
    let entries = instance
        .get_typed_func::<(Entry,), (Result<Vec<Entry>, String>,)>(&mut store, "entries")?;
    let choose =
        instance.get_typed_func::<(bool,), (Result<Choice, String>,)>(&mut store, "choose")?;
    let cleared = r#"[{"label":null,"size":2},{"label":null,"size":3}]"#;
    for (widen, failure) in [(false, "none"), (true, "TypeError")] {
        let (text,) = run.call_async(&mut store, (widen,)).await?;
        assert_eq!(text, Ok(format!("6|{cleared}|{failure}")));
        let (all,) = entries.call_async(&mut store, (entry("new", 4.0),)).await?;
        let (one,) = choose.call_async(&mut store, (true,)).await?;
        let (none,) = choose.call_async(&mut store, (false,)).await?;
        assert_eq!(none, Ok(Choice::None));
        if widen {
            assert!(all.is_err() && one.is_err());
        } else {
            assert_eq!(all, Ok(vec![entry("kept", 1.0), entry("new", 4.0)]));
            assert_eq!(one, Ok(Choice::One(entry("kept", 1.0))));
        }
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn detached_imports_acknowledge_cancellation_before_task_cleanup() -> Result<()> {
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    struct Completion(Arc<AtomicUsize>);
    impl Drop for Completion {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    let bytes = MemoryChecked.component(
        r#"
        package test:cancel;
        interface service { work: async func(value: list<string>) -> list<string>; }
        world app {
            import service;
            record failure { name: string, message: string }
            export run: async func(fail: bool) -> result<string, failure>;
        }
    "#,
        "app",
        "cancel-imports.ts",
        r#"
        import { work } from 'test:cancel/service';
        export async function run(fail: boolean) {
            const pending = work(['input', 'hé😀']);
            if (fail) throw new RangeError('original failure');
            return 'unfinished';
        }
    "#,
    )?;
    let engine = async_engine()?;
    let component = Component::new(&engine, bytes)?;
    for immediate in [false, true] {
        let mut linker = Linker::<()>::new(&engine);
        let dropped = Arc::new(AtomicUsize::new(0));
        let calls = dropped.clone();
        linker
            .instance("test:cancel/service")?
            .func_wrap_concurrent("work", move |_, (input,): (Vec<String>,)| {
                assert_eq!(input, ["input", "hé😀"]);
                let completion = Completion(calls.clone());
                Box::pin(async move {
                    let _completion = completion;
                    if !immediate {
                        std::future::pending::<()>().await;
                    }
                    Ok((vec!["output".to_owned(), "😀".to_owned()],))
                })
            })?;
        let mut store = Store::new(&engine, ());
        let instance = linker.instantiate_async(&mut store, &component).await?;
        let run = instance
            .get_typed_func::<(bool,), (std::result::Result<String, CompletionError>,)>(
                &mut store, "run",
            )?;
        for (calls, fail) in [false, true, false].into_iter().enumerate() {
            let (result,) = tokio::time::timeout(
                std::time::Duration::from_secs(5),
                run.call_async(&mut store, (fail,)),
            )
            .await??;
            let expected = if fail {
                Err(CompletionError {
                    name: "RangeError".into(),
                    message: "original failure".into(),
                })
            } else if immediate {
                Ok("unfinished".into())
            } else {
                Err(CompletionError {
                    name: "Error".into(),
                    message:
                        "Unresolved detached work at task boundary; pending operations cancelled"
                            .into(),
                })
            };
            assert_eq!(result, expected);
            assert_eq!(
                dropped.load(Ordering::SeqCst),
                calls + 1,
                "host future must be dropped exactly once before the task completes"
            );
        }
    }
    Ok(())
}
