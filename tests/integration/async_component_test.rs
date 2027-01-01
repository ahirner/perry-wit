//! Async component exports on the callback ABI (P3.8): `setTimeout` from
//! `node:timers/promises` waits on WASI P3 `monotonic-clock.wait-for`, async functions await
//! each other across host suspensions, and every call releases its task.
use anyhow::Result;
use wasmtime::{
    Store,
    component::{ComponentType, Instance, Lift},
};

use crate::engine::async_engine;
use crate::wasi_host::{self, Host};

const WIT: &str = r#"
package test:timers;
world timers {
  include wasi:cli/imports@0.3.0;
  record observation { value: f64, trace: list<f64> }
  export run: async func(x: f64) -> observation;
  export label: async func(name: string) -> string;
  export json-body: async func(text: string) -> string;
  export json-field: async func(text: string) -> string;
  export count: async func(n: u32) -> u32;
  export pressure: async func(n: u32) -> u32;
  export rotate: async func(n: u32) -> f64;
  export observers: async func(n:u32) -> f64;
  export chains: async func(n:u32) -> f64;
  export combinator-chains: async func(n:u32) -> f64;
  export reobserve: async func() -> f64;
  export combinations: async func() -> f64;
  export completion: async func(fail: bool) -> result<string, string>;
  export adopt: async func(a:string,b:string,c:string,d:string,e:string,f:string,g:string,h:string,i:string,fail:bool) -> result<string,string>;
}
"#;

const SOURCE: &str = r#"
import { setTimeout } from 'node:timers/promises';
interface Observation { value: number; trace: number[] }
interface Cell { value: number; next: Cell | null }
let finalized = 0;
export async function jsonBody(text:string) {
  const response=new Response('{"text":'+JSON.stringify(text)+',"escaped":"\\u00e9"}');
  const value=await response.json();
  const view=value.text as string;
  await setTimeout(1);
  for(let i=0;i<40;i++) {
    const temporary=await new Response('{"discard":"temporary"}').json();
    if(temporary.discard!=='temporary')throw 1;
  }
  if(view!==text || value.escaped!=='é')throw 2;
  return JSON.stringify(value);
}
const fields: string[] = await setTimeout(1, ['name']);
// A dynamic or undefined result converts to its WIT type after the module state and the promise settle.
export async function jsonField(text:string) {
  const value=await new Response(text).json();
  return value[fields[0]];
}
async function finishAdopt(label:string, fail:boolean) {
  await setTimeout(1);
  if (fail) throw 'failed:' + finalized;
  return label + ':' + finalized;
}
export async function adopt(a:string,b:string,c:string,d:string,e:string,f:string,g:string,h:string,i:string,fail:boolean) {
  try { return finishAdopt(a+b+c+d+e+f+g+h+i, fail); }
  catch { return 'caught too early'; }
  finally { finalized++; }
}
export async function completion(fail: boolean) {
  await setTimeout(1);
  if (await Promise.resolve() !== undefined) throw "expected undefined";
  if (fail) throw "failed";
  return "done";
}
export async function pressure(n: number): Promise<number> {
  let saved: Cell = { value: 17, next: null };
  const retained: Cell = { value: 3, next: saved };
  for (let i = 0; i < n; i++) {
    const cell: Cell = { value: i, next: retained };
    saved = await Promise.resolve(cell);
    if (i % 10000 === 0) {
      const pending = setTimeout(1, saved);
      const input = await pending;
      const repeated = await pending;
      if (input.value !== repeated.value) { throw new Error('repeated observation'); }
      saved = input;
    }
  }
  return saved.value + retained.next.value;
}
async function observe(p:Promise<number>, i:number) {
  const saved:{text:string}=JSON.parse('{"text":"Café 🙂","extra":true}');
  const text=saved.text;
  const result=await p;
  if(text!=='Café 🙂' || JSON.stringify(saved)!=='{"text":"Café 🙂","extra":true}')throw 1;
  return result+i;
}
export async function observers(n:number) {
 const pending=setTimeout(1,7);const jobs:Promise<number>[]=[];
 if(n===0)await pending;
 for(let i=0;i<n;i++)jobs.push(observe(pending,i));
 const values=await Promise.all(jobs);let total=0;
 for(const value of values)total+=value;
 return total;
}
async function link(p:Promise<number>){return await p+1;}
export async function combinatorChains(n:number):Promise<number> {
 let pending=setTimeout(1,3);
 for(let i=0;i<n;i++)pending=Promise.race([pending]);
 return await pending;
}
async function twice(p:Promise<number>):Promise<number> {
 const first=await p;
 const repeated=await p;
 return await setTimeout(1,first+repeated);
}
async function follow(p:Promise<number>,other:Promise<number>) {
 const first=await p;
 return first+await other;
}
export async function reobserve():Promise<number> {
 const pending=setTimeout(1,7);
 const first=twice(pending);
 const second=follow(pending,first);
 const values=await Promise.all([first,second,first]);
 const empty=await Promise.all([] as Promise<number>[]);
 const settled=await Promise.allSettled([] as Promise<number>[]);
 return values[0]+values[1]+values[2]+empty.length+settled.length;
}
export async function chains(n:number) {
 let pending=setTimeout(1,3);
 for(let i=0;i<n;i++)pending=link(pending);
 const value=await pending;
 let sum=value;
 for(let i=0;i<n;i++)sum+=await Promise.resolve(1);
 return sum;
}
async function failLater():Promise<number>{await setTimeout(1);throw 'no';}
export async function combinations():Promise<number> {
 const pending=setTimeout(1,7);
 const loser=follow(pending,setTimeout(5,2));
 const first=await Promise.race([pending,loser]);
 const original=setTimeout(1,2);const inputs:Promise<number>[]=[original];
 const copied=Promise.all(inputs);inputs[0]=Promise.resolve(99);inputs.push(Promise.resolve(100));
 if((await copied)[0]!==2)return -3;
 const settled=await Promise.allSettled([setTimeout(1,2),failLater(),Promise.resolve(4)]);
 if(settled[0].status!=='fulfilled' || settled[0].value!==2 || settled[1].status!=='rejected')return -1;
 try{await Promise.all([failLater(),setTimeout(5,8)]);return -2;}catch{}
 const cancelled=setTimeout(1000,8);
 const winner=await Promise.race([Promise.resolve(6),cancelled]);
 return first+winner;
}

async function later(v: number) {
  const a = v + 1;
  await setTimeout(1);
  return a;
}
function clockSample() { return performance.now(); }
export async function run(x: number) {
  if (!(clockSample() >= 0)) throw 3;
  const trace: number[] = [];
  const value = await setTimeout(0, x);
  trace.push(value);
  const pending = later(value);
  const first = await pending;
  trace.push(first);
  trace.push(await pending);
  return { value: first * 2, trace: trace };
}
export async function label(name: string): Promise<string> {
  const prefix = "⏱ " + name;
  return await setTimeout(2, prefix + "!");
}
export async function rotate(n: number) {
  let a = 1; let b = 2; let c = 3;
  const marker = 'é' + String(n) + '😀';
  for (let i = 0; i < n; i++) {
    const old = a; a = b; b = c;
    c = await later(old + i);
    if (i % 2 === 0) await setTimeout(1);
    if (marker[0] !== 'é' || marker[marker.length - 1] !== '😀') throw 1;
  }
  return a * 10000 + b * 100 + c;
}
export async function count(n: number) {
  let total = 0;
  for (let i = 0; i < n; i++) {
    total = total + (await setTimeout(1, i));
  }
  return total;
}
"#;

#[derive(ComponentType, Lift, Debug, PartialEq)]
#[component(record)]
struct Observation {
    value: f64,
    trace: Vec<f64>,
}

/// The timers world instantiated in a fresh store, optionally with memory checks.
async fn instantiate(check_memory: bool) -> Result<(Store<Host>, Instance)> {
    let compiler = if check_memory {
        crate::world::Compiler::MemoryChecked
    } else {
        crate::world::Compiler::Standard
    };
    wasi_host::instantiate(
        &async_engine()?,
        &compiler.component(WIT, "timers", "timers.ts", SOURCE)?,
        Host::default(),
    )
    .await
}

#[tokio::test(flavor = "current_thread")]
async fn async_witness_observes_suspension_and_error_channel() -> Result<()> {
    let body = "await setTimeout(1); if (fail) throw 'failed'; return 'done';";
    let world = |signature: &str, interface: bool| {
        if !interface {
            return format!(
                "package test:effects; world api {{ import wasi:clocks/monotonic-clock@0.3.0; export run: {signature}; }}"
            );
        }
        format!(
            "package test:effects; interface worker {{ run: {signature}; }}
        world api {{ import wasi:clocks/monotonic-clock@0.3.0; export worker; }}"
        )
    };
    let compiler = crate::world::Compiler::Standard;
    for (interface, binding) in [
        (
            false,
            format!("async function work(fail) {{{body}}} export {{work as run}};"),
        ),
        (
            true,
            format!("async function work(fail) {{{body}}} export const worker = {{run: work}};"),
        ),
        (
            true,
            format!("export const worker = {{async run(fail) {{{body}}}}};"),
        ),
    ] {
        let source = format!("import {{setTimeout}} from 'node:timers/promises'; {binding}");
        let bytes = compiler.component(
            &world("async func(fail:bool)->result<string,string>", interface),
            "api",
            "work.js",
            &source,
        )?;
        let (mut store, instance) =
            wasi_host::instantiate(&async_engine()?, &bytes, Host::default()).await?;
        let namespace = interface.then(|| {
            instance
                .get_export(&mut store, None, "test:effects/worker")
                .expect("worker interface")
                .1
        });
        let (_, member) = instance
            .get_export(&mut store, namespace.as_ref(), "run")
            .unwrap();
        let run =
            instance.get_typed_func::<(bool,), (Result<String, String>,)>(&mut store, member)?;
        assert_eq!(
            run.call_async(&mut store, (false,)).await?,
            (Ok("done".into()),)
        );
        assert_eq!(
            run.call_async(&mut store, (true,)).await?,
            (Err("failed".into()),)
        );
        for (signature, expected) in [
            ("async func(fail:bool)->string", "missing-error-channel"),
            ("func(fail:bool)->string", "async-mismatch"),
        ] {
            let error = compiler
                .component(&world(signature, interface), "api", "work.js", &source)
                .err()
                .ok_or_else(|| anyhow::anyhow!("expected {expected}"))?;
            assert!(format!("{error:#}").contains(expected), "{error:#}");
        }
    }
    let bytes = compiler.component(
        &world("async func(fail:bool)->string", false),
        "api",
        "result.ts",
        r#"
        export async function run(fail: boolean): Promise<string> {
            try {
                const names = ["ok"];
                return names[fail ? 1 : 0];
            } catch (e) { return e instanceof TypeError ? "caught" : "other"; }
        }"#,
    )?;
    let (mut store, instance) =
        wasi_host::instantiate(&async_engine()?, &bytes, Host::default()).await?;
    let run = instance.get_typed_func::<(bool,), (String,)>(&mut store, "run")?;
    for (fail, expected) in [(false, "ok"), (true, "caught")] {
        assert_eq!(run.call_async(&mut store, (fail,)).await?.0, expected);
    }
    for method in ["*run()", "async *run()"] {
        let source = format!("export const worker = {{{method} {{yield 1;}}}};");
        let error = compiler
            .component(&world("func()->u32", true), "api", "work.js", &source)
            .err()
            .ok_or_else(|| anyhow::anyhow!("expected generator rejection"))?;
        assert!(
            format!("{error:#}").contains("generator method syntax"),
            "{error:#}"
        );
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn timers_and_awaits_cross_host_suspensions() -> Result<()> {
    let (mut store, instance) = instantiate(false).await?;

    let run = instance.get_typed_func::<(f64,), (Observation,)>(&mut store, "run")?;
    let label = instance.get_typed_func::<(&str,), (String,)>(&mut store, "label")?;
    let pressure = instance.get_typed_func::<(u32,), (u32,)>(&mut store, "pressure")?;
    let count = instance.get_typed_func::<(u32,), (u32,)>(&mut store, "count")?;
    let completion = instance.get_typed_func::<(bool,), (std::result::Result<String, String>,)>(
        &mut store,
        "completion",
    )?;
    let adopt = instance.get_typed_func::<(&str,&str,&str,&str,&str,&str,&str,&str,&str,bool), (std::result::Result<String,String>,)>(&mut store, "adopt")?;
    assert_eq!(
        adopt
            .call_async(
                &mut store,
                ("a", "b", "c", "d", "e", "f", "g", "h", "i", false)
            )
            .await?,
        (Ok("abcdefghi:1".into()),)
    );
    assert_eq!(
        adopt
            .call_async(
                &mut store,
                ("a", "b", "c", "d", "e", "f", "g", "h", "i", true)
            )
            .await?,
        (Err("failed:2".into()),)
    );
    assert_eq!(
        completion.call_async(&mut store, (false,)).await?,
        (Ok("done".into()),)
    );
    assert_eq!(
        completion.call_async(&mut store, (true,)).await?,
        (Err("failed".into()),)
    );
    for round in 0..100 {
        let (observation,) = run.call_async(&mut store, (3.5,)).await?;
        assert_eq!(
            observation,
            Observation {
                value: 9.0,
                trace: vec![3.5, 4.5, 4.5]
            }
        );
        let (text,) = label.call_async(&mut store, ("ab",)).await?;
        assert_eq!(text, "⏱ ab!");
        let (total,) = count.call_async(&mut store, (5,)).await?;
        assert_eq!(total, 10);
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty(), "host resources leaked");
        if round == 49 {
            store.data_mut().memory.peak = 0;
        }
    }
    // Tasks release their regions: memory stops growing after warm-up.
    assert_eq!(
        store.data().memory.peak,
        0,
        "memory grew across async tasks"
    );

    // Overlapping calls on one instance: each task keeps its own frames and subtasks.
    let (a, b, c) = store
        .run_concurrent(async |accessor| -> wasmtime::Result<_> {
            let (a, b, c) = tokio::join!(
                count.call_concurrent(accessor, (4,)),
                run.call_concurrent(accessor, (1.0,)),
                count.call_concurrent(accessor, (6,)),
            );
            Ok((a?.0, b?.0, c?.0))
        })
        .await??;
    assert_eq!((a, c), (6, 15));
    assert_eq!(b.trace, vec![1.0, 2.0, 2.0]);
    let (a, b) = store
        .run_concurrent(async |accessor| -> wasmtime::Result<_> {
            let (a, b) = tokio::join!(
                pressure.call_concurrent(accessor, (200_000,)),
                pressure.call_concurrent(accessor, (100_000,))
            );
            Ok((a?.0, b?.0))
        })
        .await??;
    assert_eq!((a, b), (200_016, 100_016));
    assert!(
        store.data().memory.peak <= 768 * 1024,
        "async pressure grew to {} bytes",
        store.data().memory.peak
    );
    store.data_mut().memory.peak = 0;
    let (total,) = pressure.call_async(&mut store, (400_000,)).await?;
    assert_eq!(total, 400_016);
    assert_eq!(
        store.data().memory.peak,
        0,
        "longer async workload grew after warm-up"
    );
    store.assert_concurrent_state_empty();
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn cyclic_values_and_text_survive_multiple_host_suspension_states() -> Result<()> {
    let (mut store, instance) = instantiate(true).await?;
    let json_body = instance.get_typed_func::<(String,), (String,)>(&mut store, "json-body")?;
    for text in ["Café 🙂", "escaped \" text", ""] {
        assert_eq!(
            json_body
                .call_async(&mut store, (text.to_string(),))
                .await?
                .0,
            format!(
                "{{\"text\":{},\"escaped\":\"é\"}}",
                serde_json::to_string(text)?
            )
        );
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty());
    }
    let json_field = instance.get_typed_func::<(&str,), (String,)>(&mut store, "json-field")?;
    let (name,) = json_field
        .call_async(&mut store, (r#"{"name":"é"}"#,))
        .await?;
    assert_eq!(name, "é");
    let rotate = instance.get_typed_func::<(u32,), (f64,)>(&mut store, "rotate")?;
    for n in [0, 1, 2, 11] {
        let (mut a, mut b, mut c) = (1, 2, 3);
        for i in 0..n {
            (a, b, c) = (b, c, a + i + 1);
        }
        assert_eq!(
            rotate.call_async(&mut store, (n,)).await?.0,
            f64::from(a * 10000 + b * 100 + c)
        );
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty());
    }
    assert!(json_field.call_async(&mut store, ("{}",)).await.is_err());
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn native_events_cover_observers_chains_and_combinator_cleanup() -> Result<()> {
    let (mut store, instance) = instantiate(true).await?;
    assert!(
        instance
            .get_func(&mut store, "perry-internal-promise")
            .is_none()
    );
    let observers = instance.get_typed_func::<(u32,), (f64,)>(&mut store, "observers")?;
    let chains = instance.get_typed_func::<(u32,), (f64,)>(&mut store, "chains")?;
    let combinator_chains =
        instance.get_typed_func::<(u32,), (f64,)>(&mut store, "combinator-chains")?;
    let reobserve = instance.get_typed_func::<(), (f64,)>(&mut store, "reobserve")?;
    let combinations = instance.get_typed_func::<(), (f64,)>(&mut store, "combinations")?;
    for n in [0, 1, 128, 1024] {
        assert_eq!(
            observers.call_async(&mut store, (n,)).await?.0,
            f64::from(n * 7 + n * n.saturating_sub(1) / 2)
        );
        assert_eq!(
            chains.call_async(&mut store, (n,)).await?.0,
            f64::from(3 + n * 2)
        );
        assert_eq!(combinator_chains.call_async(&mut store, (n,)).await?.0, 3.0);
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty());
    }
    assert_eq!(combinations.call_async(&mut store, ()).await?.0, 13.0);
    assert_eq!(reobserve.call_async(&mut store, ()).await?.0, 49.0);
    store.assert_concurrent_state_empty();
    assert!(store.data().table.is_empty());
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn top_level_code_has_only_the_effects_of_what_it_runs() -> Result<()> {
    let wit = "package test:effects; world api { import wasi:cli/stderr@0.3.0; export run: async func(key: string) -> string; }";
    for member in ["kept[key]", "kept.body"] {
        let source = format!(
            "const value = String(JSON.parse('[1]')[0]);
            export async function run(key: string): Promise<string> {{
                const kept = JSON.parse('{{}}');
                {member} = new Response(value).body;
                return String({member}.locked) + value;
            }}"
        );
        let bytes = crate::world::Compiler::Standard.component(wit, "api", "run.ts", &source)?;
        let (mut store, instance) =
            wasi_host::instantiate(&async_engine()?, &bytes, Host::default()).await?;
        let run = instance.get_typed_func::<(&str,), (String,)>(&mut store, "run")?;
        assert_eq!(
            run.call_async(&mut store, ("body",)).await?.0,
            "false1",
            "{member}"
        );
    }
    Ok(())
}
