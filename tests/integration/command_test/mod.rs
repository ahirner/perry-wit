//! Commands: top-level statements (with top-level `await`) implement `wasi:cli/run`. Console
//! output drains through WASI P3 streams, `process.exitCode`/`process.exit` and uncaught
//! exceptions decide the result, and exceptions are values `try`/`catch` can inspect.
mod inference;
mod loops;
mod random_records;
use crate::world::Compiler::Standard;
use anyhow::Result;
use wasmtime::{
    Store,
    component::{Component, Instance, Val},
};
use wasmtime_wasi::{FsPerms, WasiCtx, p3::bindings::Command};

use crate::engine::async_engine;
use crate::output_capture;
use crate::wasi_host::{self, Host};
use output_capture::MemoryOutput;

const WIT: &str = "package test:command; world command { include wasi:cli/command@0.3.0; }";

struct Run {
    ok: bool,
    stdout: String,
    stderr: String,
}

async fn execute(source: &str) -> Result<Run> {
    execute_in(source, None).await
}

/// Run with `root` preopened as `/` when given.
async fn execute_in(source: &str, root: Option<&std::path::Path>) -> Result<Run> {
    execute_output(source, root, 1 << 20).await
}

async fn execute_output(
    source: &str,
    root: Option<&std::path::Path>,
    output_limit: usize,
) -> Result<Run> {
    let bytes = Standard.component(WIT, "command", "main.ts", source)?;
    let engine = async_engine()?;
    let component = Component::new(&engine, bytes)?;
    let (stdout, stderr) = (MemoryOutput::new(output_limit), MemoryOutput::new(1 << 20));
    let mut builder = WasiCtx::builder();
    builder.stdout(stdout.clone()).stderr(stderr.clone());
    if let Some(root) = root {
        builder.preopened_dir(root, "/", FsPerms::ReadWrite)?;
    }
    let mut store = wasi_host::store(&engine, Host::new(builder.build()));
    let linker = wasi_host::linker(&engine)?;
    let command = Command::instantiate_async(&mut store, &component, &linker).await?;
    let result = store
        .run_concurrent(async move |store| command.wasi_cli_run().call_run(store).await)
        .await??;
    let text = |output: &MemoryOutput| String::from_utf8(output.contents().to_vec()).unwrap();
    Ok(Run {
        ok: result.is_ok(),
        stdout: text(&stdout),
        stderr: text(&stderr),
    })
}

#[tokio::test(flavor = "current_thread")]
async fn isolated_units_project_to_one_scalar_in_guest_strings_and_keys() -> Result<()> {
    let run = execute(r#"
const high = String.fromCharCode(0xd83d), replacement = "�";
const o: Record<string, number> = {};
o[high] = 1;
o[replacement] += 1;
console.log(high === replacement, high.indexOf(replacement), high.repeat(2).charCodeAt(1));
console.log(JSON.parse(JSON.stringify({k: high})).k, JSON.parse('"\\ude00"'), String.fromCodePoint(0xd83d));
for (const k in o) console.log(k, o[k], high in o, Object.hasOwn(o, high));
"#).await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "true 0 65533\n� � �\n� 2 true true\n");
    Ok(())
}

/// One command compiled against the default world and against a world importing
/// `wasi:clocks/timezone`, on stock Wasmtime WASI at New York's winter and summer offsets.
#[tokio::test(flavor = "current_thread")]
async fn temporal_now_uses_the_host_zone_only_when_the_world_imports_it() -> Result<()> {
    use std::time::Duration;
    use wasmtime_wasi::p3::bindings::clocks::system_clock::Instant;
    struct Fixed(Duration);
    impl wasmtime_wasi::HostWallClock for Fixed {
        fn resolution(&self) -> Duration {
            Duration::from_nanos(1)
        }
        fn now(&self) -> Duration {
            self.0
        }
    }
    const TIMEZONE: &str = "wasi:clocks/timezone@0.3.0";
    const SOURCE: &str = r#"const zone = Temporal.Now.timeZoneId();
        const json = JSON.parse("{}");
        console.log(Temporal.Now.plainDateTimeISO().toString(), zone,
            Temporal.Now.plainDateISO(zone).toString(), Temporal.Now.plainDateISO(json.zone).toString());"#;
    let opt_in = "package test:command; world command { include wasi:cli/command@0.3.0; import wasi:clocks/timezone@0.3.0; }";
    let engine = async_engine()?;
    for (wit, zone, winter, summer) in [
        (
            WIT,
            None,
            "2026-01-15T04:30:00 UTC 2026-01-15 2026-01-15",
            "2026-07-15T04:30:00 UTC 2026-07-15 2026-07-15",
        ),
        (
            opt_in,
            Some("America/New_York"),
            "2026-01-14T23:30:00 America/New_York 2026-01-14 2026-01-14",
            "2026-07-15T00:30:00 America/New_York 2026-07-15 2026-07-15",
        ),
    ] {
        let bytes = Standard.component(wit, "command", "main.ts", SOURCE)?;
        let component = Component::new(&engine, bytes)?;
        let ty = component.component_type();
        let imports_timezone = ty.imports(&engine).any(|(name, _)| name == TIMEZONE);
        assert_eq!(imports_timezone, zone.is_some());
        for (seconds, hours, expected) in [(1_768_451_400, -5, winter), (1_784_089_800, -4, summer)]
        {
            let (stdout, stderr) = (MemoryOutput::new(1 << 20), MemoryOutput::new(1 << 20));
            let mut builder = WasiCtx::builder();
            builder
                .stdout(stdout.clone())
                .stderr(stderr.clone())
                .wall_clock(Fixed(Duration::from_secs(seconds)));
            let mut store = wasi_host::store(&engine, Host::new(builder.build()));
            let mut linker = wasi_host::linker(&engine)?;
            if let Some(zone) = zone {
                let mut timezone = linker.instance(TIMEZONE)?;
                timezone.func_wrap("utc-offset", move |_, (at,): (Instant,)| {
                    assert_eq!((u64::try_from(at.seconds)?, at.nanoseconds), (seconds, 0));
                    Ok((Some(hours * 3_600_000_000_000_i64),))
                })?;
                timezone.func_wrap("iana-id", move |_, ()| Ok((Some(zone.to_owned()),)))?;
            }
            let command = Command::instantiate_async(&mut store, &component, &linker).await?;
            let result = store
                .run_concurrent(async move |store| command.wasi_cli_run().call_run(store).await)
                .await??;
            let text = |output: &MemoryOutput| String::from_utf8(output.contents().to_vec());
            assert!(result.is_ok(), "{}", text(&stderr)?);
            assert_eq!(text(&stdout)?, format!("{expected}\n"));
        }
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn console_timers_and_exceptions() -> Result<()> {
    let run = execute(
        r#"
import { setTimeout } from 'node:timers/promises';
async function later(value: number) {
  await setTimeout(1);
  if (value < 0) { throw new RangeError("negative " + value); }
  return value * 2;
}
console.log("hello", 1.5, true, -3);
console.error("to stderr");
let total = 0;
for (let i = 0; i < 3; i++) {
  total = total + (await later(i));
  console.log("step " + i);
}
try {
  await later(-1);
} catch (e) {
  if (e instanceof RangeError) console.log("caught " + e.message);
} finally {
  console.log("finally " + total);
}
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "hello 1.5 true -3\nstep 0\nstep 1\nstep 2\ncaught negative -1\nfinally 6\n"
    );
    assert_eq!(run.stderr, "to stderr\n");
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn promise_jobs_run_in_registration_order_between_host_events() -> Result<()> {
    let run = execute(
        r#"
const log = [];
const ready = Promise.resolve(1);
setTimeout(() => console.log(log.join(",")), 0);
queueMicrotask(() => { log.push("micro"); queueMicrotask(() => log.push("nested")); });
ready.then(() => log.push("reaction"));
async function step() {
  log.push("start");
  await 0;
  log.push("resume");
  await ready;
  log.push("last");
}
step();
async function* sequence() {
  log.push("yield");
  yield 1;
  log.push("again");
}
const iterator = sequence();
iterator.next();
iterator.next();
Promise.all([ready]).then(() => log.push("all"));
Promise.all([ready, 2]).then(values => log.push("mixed:" + JSON.stringify(values)));
Promise.race([ready]).then(() => log.push("race"));
Promise.allSettled([ready]).then(() => log.push("settled"));
const sparse = [ready, ready];
delete sparse[0];
Promise.all(sparse).then(values => log.push("all:" + JSON.stringify(values)));
Promise.race(sparse).then(value => log.push("race:" + String(value)));
ready.then(() => {}).then(() => log.push("after"));
try { queueMicrotask(); } catch (e) { log.push(e instanceof TypeError ? "bad" : "wrong"); }
log.push("end");
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "start,yield,bad,end,micro,reaction,resume,again,nested,last,all,mixed:[1,2],race,settled,all:[null,1],race:undefined,after\n"
    );

    let run = execute(
        r#"
const ready = Promise.resolve(3);
let order = "";
ready.then(() => { order += "a"; }).then(() => { order += "b"; }).then(() => { order += "c"; });
const all = Promise.all([ready]);
const values: any = await all;
values[0] = "x";
console.log(order, values[0]);
console.log(values === await all);
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "ab x\ntrue\n");

    let run = execute(
        r#"
const log = [];
let settle, resolve;
const input = new Promise(send => { settle = send; });
const outer = new Promise(send => { resolve = send; });
resolve(input);
settle(1);
outer.then(() => log.push("outer"));
const thenable = {
  get then() {
    log.push("get");
    return send => { log.push("then"); send(2); };
  }
};
Promise.resolve(thenable).then(() => log.push("inner"));
await 0;
log.push("one");
await 0;
log.push("two");
await 0;
console.log(log.join(","));
const a = Promise.reject("a").catch(value => value);
const b = Promise.resolve("b").then(value => { throw value; });
console.log(await Promise.race([a,b]));
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "get,then,one,inner,two,outer\na\n");
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn nested_exits_and_uncaught_exceptions_decide_the_command_result() -> Result<()> {
    // `process.exitCode` and a top-level `process.exit` are `node.process.exit_status` contracts.
    // `process.exit` unwinds without running `catch` or `finally`.
    let run = execute(r#"
function stop() { process.exit(0); return 1; }
try { console.log("a"); stop(); } catch { console.log("caught"); } finally { console.log("finally"); }
console.log("unreachable");
"#)
    .await?;
    assert!(run.ok);
    assert_eq!(run.stdout, "a\n");

    for (source, output) in [
        (
            r#"
queueMicrotask(() => { console.log("job"); process.exit(1); });
queueMicrotask(() => { console.log("next job"); });
setTimeout(() => { console.log("timer"); }, 1);
console.log("main");
"#,
            "main\njob\n",
        ),
        (
            r#"
async function stop() { console.log("inner"); process.exit(1); }
async function start() { try { stop(); } catch { console.log("caught"); } finally { console.log("finally"); } }
start();
console.log("after");
"#,
            "inner\n",
        ),
        (
            r#"
const registry = new FinalizationRegistry<number>(() => { console.log("cleanup"); process.exit(1); });
function register() { for (let i = 0; i < 3; i++) registry.register({ i }, i); }
register();
setTimeout(() => { console.log("timer"); }, 1);
await 0;
let size = 0;
for (let i = 0; i < 60000; i++) size += JSON.stringify({ i, s: "x" + i }).length;
console.log("main");
"#,
            "main\ncleanup\n",
        ),
    ] {
        let run = execute(source).await?;
        assert!(!run.ok);
        assert_eq!(run.stdout, output);
    }

    let run = execute(r#"console.log("x"); throw new TypeError("bad");"#).await?;
    assert!(!run.ok);
    assert_eq!(run.stdout, "x\n");
    assert_eq!(run.stderr, "Uncaught TypeError: bad\n");

    let run = execute("throw 42;").await?;
    assert!(!run.ok);
    assert_eq!(run.stderr, "Uncaught 42\n");
    Ok(())
}

fn world(cli: &str, export: &str) -> String {
    format!(
        "package test:dual; world dual {{ include wasi:cli/{cli}@0.3.0; export double: {export}; }}"
    )
}

async fn instantiate(world: &str, source: &str) -> Result<(Store<Host>, Instance, MemoryOutput)> {
    let bytes = Standard.component(world, "dual", "dual.ts", source)?;
    let engine = async_engine()?;
    let component = Component::new(&engine, bytes)?;
    let stdout = MemoryOutput::new(1 << 10);
    let mut builder = WasiCtx::builder();
    builder.stdout(stdout.clone());
    let mut store = wasi_host::store(&engine, Host::new(builder.build()));
    let instance = wasi_host::linker(&engine)?
        .instantiate_async(&mut store, &component)
        .await?;
    Ok((store, instance, stdout))
}

#[tokio::test(flavor = "current_thread")]
async fn process_exit_traps_a_library_export_instead_of_returning() -> Result<()> {
    for (signature, body, output) in [
        (
            "async func(x: s32) -> s32",
            r#"
export async function double(x: number) {
  queueMicrotask(() => { console.log("job"); process.exit(1); });
  return x * 2;
}
"#,
            "job\n",
        ),
        (
            "async func(x: s32) -> s32",
            r#"
const registry = new FinalizationRegistry<number>(() => { console.log("cleanup"); process.exit(0); });
function register(x: number) { for (let i = 0; i < 3; i++) registry.register({ i }, x); }
export async function double(x: number) {
  register(x);
  await 0;
  let size = 0;
  for (let i = 0; i < 60000; i++) size += JSON.stringify({ i, s: "x" + i }).length;
  return size > 0 ? x * 2 : 0;
}
"#,
            "cleanup\n",
        ),
        (
            "async func(x: s32) -> result<s32, string>",
            r#"
export async function double(x: number) {
  queueMicrotask(() => { process.exit(1); });
  await new Promise<void>(resolve => { setTimeout(resolve, 1); });
  console.log("later");
  return x * 2;
}
"#,
            "",
        ),
        (
            "async func(x: s32) -> result<s32, string>",
            r#"
export async function double(x: number) {
  await 0;
  if (x > 0) process.exit(0);
  return x * 2;
}
"#,
            "",
        ),
        (
            "async func(x: s32) -> future<s32>",
            r#"
async function later(x: number) { await 0; return x * 2; }
export async function double(x: number) {
  queueMicrotask(() => { process.exit(1); });
  return later(x);
}
"#,
            "",
        ),
        (
            "func(x: s32) -> result<s32, string>",
            r#"
export function double(x: number) {
  if (x > 0) process.exit(0);
  return x * 2;
}
"#,
            "",
        ),
        (
            "func(x: s32) -> result<s32, string>",
            r#"
export function double(x: number) {
  queueMicrotask(() => { process.exit(0); });
  return x * 2;
}
"#,
            "",
        ),
    ] {
        let (mut store, instance, stdout) = instantiate(&world("imports", signature), body).await?;
        let double = instance
            .get_func(&mut store, "double")
            .ok_or_else(|| anyhow::anyhow!("{signature} is not exported"))?;
        let called = double
            .call_async(&mut store, &[Val::S32(1)], &mut [Val::Bool(false)])
            .await;
        assert!(called.is_err(), "{signature}: {body}");
        assert_eq!(String::from_utf8(stdout.contents().to_vec())?, output);
    }
    Ok(())
}

/// With exported functions, the top-level statements initialize the module once: `run` and
/// every export wait for that initialization, whichever entry point the host calls first.
#[tokio::test(flavor = "current_thread")]
async fn commands_and_exports_share_one_initialization() -> Result<()> {
    let dual = |export: &str| world("command", &format!("{export}(x: s32) -> s32"));
    for (export, source, results, output) in [
        (
            "async func",
            r#"
import { setTimeout } from 'node:timers/promises';
let calls = 0;
await setTimeout(1);
console.log("initialized");
export async function double(x: number) {
  calls += 1;
  return x * 2 + calls;
}
"#,
            (3, 4),
            "initialized\n",
        ),
        (
            "async func",
            r#"
const body = new Response(new Uint8Array([3, 4])).body;
let boot = 0;
if (body !== null) {
  for await (const chunk of body) {
    for (let i = 0; i < chunk.length; i++) boot += chunk[i];
  }
}
let calls = 0;
export async function double(x: number) {
  calls += 1;
  return x * 2 + boot + calls;
}
"#,
            (10, 11),
            "",
        ),
        (
            "func",
            r#"
let value = 0;
const enqueue = queueMicrotask;
export function double(x: number) {
  Promise.resolve().then(() => { value = value * 10 + x; });
  enqueue(() => { value = value * 10 + x * 2; });
  return value;
}
"#,
            (0, 12),
            "",
        ),
        (
            "func",
            "let total = [1, 2, 3].reduce((a, b) => a + b, 34); export function double(x: number) { total += x; return total; }",
            (41, 42),
            "",
        ),
    ] {
        let (mut store, instance, stdout) = instantiate(&dual(export), source).await?;
        let command = Command::new(&mut store, &instance)?;
        let double = instance.get_typed_func::<(i32,), (i32,)>(&mut store, "double")?;
        assert_eq!(
            double.call_async(&mut store, (1,)).await?.0,
            results.0,
            "{export}"
        );
        let result = store
            .run_concurrent(async move |store| command.wasi_cli_run().call_run(store).await)
            .await??;
        assert!(result.is_ok(), "{export}");
        assert_eq!(
            double.call_async(&mut store, (1,)).await?.0,
            results.1,
            "{export}"
        );
        assert_eq!(String::from_utf8(stdout.contents().to_vec())?, output);
    }

    let error = |export: &str, source: &str| {
        let message = format!(
            "{:#}",
            Standard
                .component(&dual(export), "dual", "dual.ts", source)
                .unwrap_err()
        );
        assert!(!message.contains("error[internal]:"), "{message}");
        message
    };
    for source in [
        "import { setTimeout } from 'node:timers/promises'; const factor = Number('2'); export function double(x: number) { queueMicrotask(() => { setTimeout(1); }); return x * factor; }",
        "import { setTimeout } from 'node:timers/promises'; const registry = new FinalizationRegistry(() => { setTimeout(1); }); export function double(x: number) { registry.register({}, x); return x * 2; }",
    ] {
        let pending = error("func", source);
        assert!(
            pending.contains("double can start asynchronous host work"),
            "{pending}"
        );
    }
    for source in [
        "import { setTimeout } from 'node:timers/promises'; await setTimeout(1); export function double(x: number): number { return x * 2; }",
        "const body = new Response(new Uint8Array([1])).body; if (body !== null) { for await (const _ of body) {} } export function double(x: number): number { return x * 2; }",
    ] {
        let synchronous = error("func", source);
        assert!(
            synchronous.contains("double requires asynchronous module initialization"),
            "{synchronous}"
        );
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn node_fs_reports_node_errors_and_resolves_paths_like_posix() -> Result<()> {
    let root = tempfile::tempdir()?;
    std::fs::write(root.path().join("fixture.txt"), "é\0abc")?;
    let run = execute_in(
        r#"
import { readFile, writeFile, stat, readdir, mkdir, unlink, rmdir } from 'node:fs/promises';
async function message(pending: Promise<number>) {
  try { await pending; } catch (e) { if (e instanceof Error) console.log(e.message); }
}


async function text(path: string) { await readFile(path, 'utf8'); return 0; }
async function made(path: string) { await mkdir(path); return 0; }
async function removed(path: string) { await rmdir(path); return 0; }
await message(text('missing.txt'));
await message(made('.'));
await message(removed('nope/deeper'));
await message(text('sub/../fixture.txt'));
await mkdir('sub');
async function readText(path: string) { return await readFile(path, { encoding: 'utf8' }); }
console.log((await readText('./sub/../fixture.txt')).toUpperCase() === "É\0ABC");
const files: Record<string, any> = { out: new Uint8Array([104, 195, 169, 255]) };
await writeFile('/sub/out.bin', files.out as Uint8Array);
console.log(await readFile('sub/out.bin', 'utf8'), (await readFile('sub/out.bin')).byteLength);
const info = await stat('sub');
console.log(Object.prototype.toString.call(info), info.isDirectory(), info.isFile(), (await readdir('/sub')).length);
await unlink('sub/out.bin');
await rmdir('sub');
console.log((await readdir('.')).length);
"#,
        Some(root.path()),
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "ENOENT: no such file or directory, open 'missing.txt'\n\
         EEXIST: file already exists, mkdir '.'\n\
         ENOENT: no such file or directory, rmdir 'nope/deeper'\n\
         ENOENT: no such file or directory, open 'sub/../fixture.txt'\n\
         true\nhé\u{FFFD} 4\n[object Object] true false 1\n1\n"
    );
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn native_nullable_values_preserve_declared_absence_states() -> Result<()> {
    let run = execute(
        r#"
function numberState(value: number | null | undefined) {
  if (value === null) return 'null';
  if (value === undefined) return 'undefined';
  const required: number = value;
  return 'number:' + required;
}
function textState(value: string | null | undefined) {
  if (value === null) return 'null';
  if (value === undefined) return 'undefined';
  return 'string:' + value;
}
const number: number | null = null;
const text: string | null = null;
const flag: boolean | null | undefined = null;
console.log(numberState(number), numberState(undefined), numberState(4));
console.log(textState(text), textState(undefined), textState('yes'));
console.log(number, text, flag, typeof number, typeof text, typeof flag);
console.log(number === undefined, text === undefined, flag === undefined);
const values: (string | null)[] = ['yes', null];
console.log(textState(values[0]), textState(values[1]), textState(values[2]));
const data = JSON.parse('{"nil":null,"count":4,"text":"yes","flag":false}');
const a: number | null | undefined = data.nil;
const b: number | null | undefined = data.missing;
const c: number | null | undefined = data.count;
console.log(numberState(a), numberState(b), numberState(c));
const absent: string | undefined = undefined;
console.log(JSON.stringify({ number, text, flag, absent }));
try { const required: string = absent; console.log(required); } catch (e) { console.log('undefined required'); }
try { const required: number = number; console.log(required); } catch (e) { console.log('native required'); }
try { const required: number = data.nil; console.log(required); } catch (e) { console.log('null required'); }
try { const required: number = data.missing; console.log(required); } catch (e) { console.log('missing required'); }
try { const required: number = data.flag; console.log(required); } catch (e) { console.log('boolean required'); }
"#,
    ).await?;
    assert!(run.ok, "{}\nstdout:\n{}", run.stderr, run.stdout);
    assert_eq!(
        run.stdout,
        "null undefined number:4\nnull undefined string:yes\nnull null null object object object\nfalse false false\nstring:yes null undefined\nnull undefined number:4\n{\"number\":null,\"text\":null,\"flag\":null}\nundefined required\nnative required\nnull required\nmissing required\nboolean required\n"
    );
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn json_absence_is_distinct_from_null() -> Result<()> {
    let run = execute(
        r#"
const value = JSON.parse('{"a":null,"zero":0,"no":false,"text":""}');
const missing = value.missing;
console.log(value.a === null, null === value.a, value.a === undefined);
console.log(missing === undefined, undefined === missing, missing === null);
console.log(value.a !== null, value.a !== undefined, missing !== null);
console.log(value.zero === null, value.no === null, value.text === null);
console.log(typeof value.a, typeof missing);
const list = JSON.parse('[null]');
console.log(list[0] === null, list[1] === undefined, list[1] === null);
try { const text: string = missing; console.log(text); } catch (e) { console.log('required'); }
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "true true false\ntrue true false\nfalse true true\nfalse false false\nobject undefined\ntrue true false\nrequired\n"
    );
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn command_drains_external_work_and_exports_cancel_it() -> Result<()> {
    const DETACHED: &str =
        "Unresolved detached work at task boundary; pending operations cancelled";
    let root = tempfile::tempdir()?;
    std::fs::write(root.path().join("fixture.txt"), vec![b'x'; 1024 * 1024])?;
    let run = execute_in(
        r#"
import { readFile, readdir, stat } from 'node:fs/promises';
import { setTimeout } from 'node:timers/promises';
async function verify() {
    const bytes = readFile('fixture.txt');
    const names = readdir('.');
    const info = stat('fixture.txt');
    console.log((await bytes).length, (await names).length, (await info).size);
    await setTimeout(1);
    console.log('done');
}
verify();
"#,
        Some(root.path()),
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "1048576 1 1048576\ndone\n");

    let run = execute("new Promise(() => {}); setTimeout(() => console.log('fired'), 1);").await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout, "fired\n");

    let run = execute("Promise.reject(new Error('handled')).catch(() => {}); setTimeout(() => { throw new Error('timer'); }, 1);").await?;
    assert!(!run.ok);
    assert_eq!(run.stderr, "Uncaught Error: timer\n");

    for body in [
        "export async function run():Promise<string>{setTimeout(60000);return await Promise.resolve('ready');}",
        "setTimeout(60000);export async function run():Promise<string>{return 'ready';}",
    ] {
        let bytes = Standard.component(
            "package test:detached; world boundary {import wasi:clocks/monotonic-clock@0.3.0;import wasi:cli/stderr@0.3.0;export run:async func()->string;}",
            "boundary",
            "detached.ts",
            &format!("import {{setTimeout}} from 'node:timers/promises';{body}"),
        )?;
        let stderr = MemoryOutput::new(8192);
        let (mut store, instance) = wasi_host::instantiate(
            &async_engine()?,
            &bytes,
            Host::new(WasiCtx::builder().stderr(stderr.clone()).build()),
        )
        .await?;
        let run = instance.get_typed_func::<(), (String,)>(&mut store, "run")?;
        let result = tokio::time::timeout(
            std::time::Duration::from_secs(5),
            run.call_async(&mut store, ()),
        )
        .await?;
        assert!(result.is_err(), "{body}");
        assert_eq!(
            String::from_utf8(stderr.contents().to_vec())?,
            format!("Uncaught Error: {DETACHED}\n"),
            "{body}"
        );
        assert!(store.data().table.is_empty(), "{body}");
    }
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn writer_close_waits_for_queued_writes_and_propagates_failure() -> Result<()> {
    let run = execute(
        r#"
import { Writable } from 'node:stream';
async function observed(pending: Promise<void>, trace: number[]) { await pending; trace.push(1); }
const writer = Writable.toWeb(process.stdout).getWriter();
const trace: number[] = [];
const first = writer.write(new Uint8Array(65536));
const observer = observed(first, trace);
await writer.close();
trace.push(2);
await observer;
console.error(JSON.stringify(trace));
"#,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout.len(), 65536);
    assert_eq!(run.stderr, "[1,2]\n");

    let run = execute_output(
        r#"
import { Writable } from 'node:stream';
const writer = Writable.toWeb(process.stdout).getWriter();
const first = writer.write(new Uint8Array(65536));
const second = writer.write(new Uint8Array(65536));
const closed = writer.close();
let failed = 0;
try { await first; } catch { }
try { await second; } catch { failed++; }
try { await closed; } catch { failed++; }
console.error(failed);
"#,
        None,
        3,
    )
    .await?;
    assert!(run.ok, "{}", run.stderr);
    assert_eq!(run.stdout.len(), 3);
    assert_eq!(run.stderr, "2\n");
    Ok(())
}
