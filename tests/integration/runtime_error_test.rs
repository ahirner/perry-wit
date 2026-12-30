use crate::core_program::Program;
use crate::world::Compiler::{MemoryChecked, Standard};
use crate::{output_capture, wasi_host};
use anyhow::Result;
use std::time::Duration;
use wasmtime::component::{Component, ComponentType, Instance, Lift, Linker};
use wasmtime::{Engine, Store};
use wasmtime_wasi::WasiCtx;
use wasmtime_wasi_http::{WasiBody, WasiHttpHooks};

#[test]
fn switch_selects_once_and_enters_only_reachable_handlers() -> anyhow::Result<()> {
    crate::node_oracle::assert_numbers(
        r#"
export function fallthrough(value: number) {
    let n = 0;
    for (let i = 0; i < 2; i++) {
        switch (value + i) {
            case ++n: continue;
            default: n *= 2;
            case 4: n += 3;
            case ++n: break;
        }
        n += 10;
    }
    return n;
}
export function caught() {
    try { return String(1).length; }
    catch (e: any) { return e && e.name === "TypeError" ? -1 : -2; }
}
export function alias() {
    const g: any = globalThis;
    const saved = g.TypeError;
    g.TypeError = 7;
    const answer = saved.name === "TypeError" && g.TypeError === 7;
    g.TypeError = saved;
    return answer ? 2 : 1;
}
export function same() {
    const make = TypeError;
    const err = make("oops");
    return make === globalThis.TypeError && make.name === err.name && err.message === "oops" ? 1 : 0;
}
"#,
        &[
            ("fallthrough", &[1.], 2.),
            ("fallthrough", &[4.], 45.),
            ("caught", &[], 1.),
            ("alias", &[], 2.),
            ("same", &[], 1.),
        ],
    )
}

#[test]
fn error_classes_causes_rethrows_primitives_and_rejections_preserve_values() {
    let source = r#"
interface Detail { code:string }
interface Nested { pair:[Detail,string]; table:Record<string,Detail> }
const atModule=[3,4]; let preserved=false;
try { try { throw atModule; } catch (reason) { throw reason; } }
catch (reason) { preserved=Array.isArray(reason) && reason===atModule; }
async function fail() {const values:number[]=[];return values[0];}
async function rejectLater<T>(value:T) {await Promise.resolve(0);throw value;}
function forward<T>(p: Promise<T>): Promise<T> { return p; }
export async function run() {
 if(!preserved)return 33;
 const original=new ReferenceError('original');
 const detail:Detail={code:'E_TEST'};
 const error=new SyntaxError('outer',{cause:original});
 if(error.name!=='SyntaxError' || error.message!=='outer' || !(error instanceof Error))return 1;
 if(error.cause!==original || !(error.cause instanceof ReferenceError))return 2;
 try{throw error;}catch(e){if(e!==error || e.cause.name!=='ReferenceError')return 3;}
 const record=new Error('record',{cause:detail});
 detail.code='E_CHANGED';
 if(record.cause!==detail || record.cause!==record.cause || record.cause.code!=='E_CHANGED')return 4;
 const number=new Error('number',{cause:42});
 if(number.cause!==42)return 5;
 try{throw number.cause;}catch(e){if(e!==number.cause)return 9;}
 const children:Detail[]=[detail];const arrayError=new Error('array',{cause:children});
 if(arrayError.cause.length!==1 || arrayError.cause[0]!==detail)return 10;
 const pair:[Detail,string]=[detail,'kept'];
 const table:Record<string,Detail>={first:detail};
 const nested:Nested={pair,table};const nestedError=new Error('nested',{cause:nested});
 if(nestedError.cause.pair!==pair || nestedError.cause.table!==table)return 20;
 try{throw null;}catch(e){if(e!==null)return 6;}
 try{throw undefined;}catch(e){if(e!==undefined)return 7;}
 let first=new Error('placeholder');
 try{throw 42;}catch(e){first=e;if(e!==42)return 11;}
 try{throw 42;}catch(e){if(e!==first || typeof e!=="number")return 12;}
 try{throw false;}catch(e){if(e!==false || typeof e!=="boolean" || e instanceof Error)return 13;}
 try{throw 'value';}catch(e){if(e!=='value')return 14;}
 try{throw 9007199254740993n;}catch(e){first=e;if(e!==9007199254740993n || 1n===e)return 15;}
 try{throw 9007199254740993n;}catch(e){if(e!==first)return 16;}
 try { throw 0; } catch (reason) {
   const entries = [{reason}, {}];
   const stored = entries[0].reason;
   if (reason || stored !== 0 || entries[1].reason !== undefined) return 38;
   if (reason.message !== undefined) return 34;
   try { return reason.message.length > 0 ? 35 : 36; }
   catch (error) { if (!(error instanceof TypeError)) return 37; }
 }
 const a=new Error('same');const b=new Error('same');if(a===b)return 17;
 const nanPending=Promise.reject(NaN);
 try{await nanPending;}catch(e){first=e;}
 try{await nanPending;}catch(e){if(e===first)return 18;}
 const pending=fail();let saved=new Error('placeholder');
 try{await pending;}catch(e){saved=e;}
 try{await pending;}catch(e){if(e!==saved || !(e instanceof TypeError))return 19;}
 const rows:number[][]=[[1,2],[3,4]];
 try{throw error;}catch(e){if(e!==error)return 21;}
 if(rows[0][1]!==2)return 22;
 try{const missing=rows[2][0];return 23;}
 catch(e){if(e===error || !(e instanceof TypeError))return 24;}
 const symbol=Symbol("caught");
 try{await Promise.reject(symbol);}catch(e){if(String(e)!=="Symbol(caught)")return 25;}
 const numbers = []; numbers.push(2, 4); const alias = numbers;
 const forwarded: Promise<never> = forward(Promise.reject(alias)).catch(reason => { throw reason; });
 try { await forwarded; } catch (reason) {
   numbers[0] = 9;
   if (reason !== alias || String(reason) !== "9,4") return 32;
 }
 const thrown={text:"before",toString(){return this.text;}};
 try{await rejectLater(thrown);}catch(e){thrown.text="after";if(e!==thrown || String(e)!=="after")return 26;}
 try{await Promise.all([Promise.reject(thrown)]);}catch(e){if(String(e)!=="after")return 29;}
 try{await new Promise<void>((ok,reject)=>reject(thrown));}catch(e){if(e!==thrown)return 30;}
 let reads=0;
 const accessor={};
 Object.defineProperty(accessor,"toString",{get(){reads++;return ()=>String(reads);}});
 try{await Promise.reject(accessor);}catch(e){if(reads!==0 || String(e)!=="1" || reads!==1)return 31;}
 try{throw {toString(){return symbol;}};}catch(e){
  try{String(e);return 27;}catch(conversion){if(!(conversion instanceof TypeError))return 28;}
 }
 try{try{throw error;}finally{return 0;}}catch(e){return 8;}
}
export function json() {
 try{JSON.parse('{"é":"🙂",bad}');}catch(e){
  if(!(e instanceof SyntaxError) || e.name!=='SyntaxError')return 1;
  if(e.message!=='Invalid JSON at byte 13 (line 1, column 10)')return 2;
 }
 try{JSON.parse('{\r\n"x":bad}');}catch(e){
  if(e.message!=='Invalid JSON at byte 7 (line 2, column 5)')return 3;
 }
 return 0;
}
"#;
    let mut program = Program::checked(source, "errors.ts");
    program.stress_collection(true);
    assert_eq!(program.outcome("run", &[]), (0.0, 0));
    assert_eq!(program.outcome("json", &[]), (0.0, 0));
}

#[test]
fn string_conversion_observes_an_own_tag_on_records_and_rejections() {
    let source = r#"
async function reject(value) { throw { ...value, id: 1 }; }
export async function run() {
  const key = Symbol.toStringTag;
  const tagged = { [key]: "Tagged" };
  if (String(tagged) !== "[object Tagged]") return 1;
  try { await reject(tagged); }
  catch (reason) { return String(reason) === "[object Tagged]" ? 0 : 2; }
  return 3;
}
"#;
    assert_eq!(
        Program::checked(source, "record-tag.ts").outcome("run", &[]),
        (0.0, 0)
    );
}

#[test]
fn string_describes_a_rejected_symbol_without_guest_conversion_methods() {
    let source = r#"
function throwSymbol() { throw Symbol("nested"); }
function capture() {
  try { throwSymbol(); }
  catch (reason) { return { reason, inner: [{ reason }] }; }
}
export async function run() {
  try { return (Object(Symbol("wrapped")) + "").length + 6; }
  catch (error) { if (!(error instanceof TypeError)) return 7; }
  try { return Object(Symbol("numeric")) - 1; }
  catch (error) { if (!(error instanceof TypeError)) return 8; }
  const captured = capture();
  if (typeof captured.reason !== "symbol" || String(captured.inner[0].reason) !== "Symbol(nested)") return 5;
  try {
    await Promise.reject(Symbol("reason"));
  } catch (e) {
    if (String(e) !== "Symbol(reason)") return 1;
    try { return `${e}`.length + 3; }
    catch (error) { return error instanceof TypeError ? 0 : 4; }
  }
  return 2;
}
"#;
    assert_eq!(
        Program::checked(source, "symbol.ts").outcome("run", &[]),
        (0.0, 0)
    );
}

#[test]
fn caught_record_converts_its_original_receiver_and_environment_after_rejection() {
    let source = r#"
function throwLabel(first: boolean) {
  if (first) throw { toString() { return "first"; } };
  throw { toString() { return "second"; } };
}
function stringify(reason) { return String(reason); }
function label(first: boolean) {
  try { throwLabel(first); } catch (reason) { return stringify(reason); }
}
async function fail(suffix: string[]) {
  await Promise.resolve(0);
  const reason = {
    prefix: "before",
    toString() { return this.prefix + suffix[0]; }
  };
  try { throw reason; } finally { reason.prefix = "caught"; }
}
export async function run() {
  if (label(true) !== "first" || label(false) !== "second") return 6;
  const values = [1, 2];
  const alias = values;
  const caught = [];
  try {
    try { throw alias; } finally { values[0] = 4; }
  } catch (reason) {
    if (String(reason) !== "4,2") return 4;
    caught.push(reason);
  }
  values.push(6);
  if (String(caught[0]) !== "4,2,6") return 5;
  const suffix = ["old"];
  let valueOfCalls = 0;
  try { throw { valueOf() { valueOfCalls++; return 7; } }; }
  catch (reason) {
    if (String(reason) !== "[object Object]" || valueOfCalls !== 0) return 3;
  }
  try {
    try { await fail(suffix); } catch (reason) { throw reason; }
  } catch (reason) {
    suffix[0] = "-first";
    const first = String(reason);
    suffix[0] = "-again";
    return first === "caught-first" && String(reason) === "caught-again" ? 0 : 1;
  }
  return 2;
}
"#;
    let mut program = Program::checked(source, "deferred-throw.ts");
    program.stress_collection(true);
    assert_eq!(program.outcome("run", &[]), (0.0, 0));
}

#[test]
fn javascript_names_observe_the_global_object_when_evaluated() {
    let source = r#"
const moduleReceiver = this;
const read = () => this;
function receiver() { return this; }
function encode(f) { return f("a/b"); }
export function run() {
  const obj = { read, receiver };
  if (moduleReceiver !== undefined || obj.read() !== undefined) return 13;
  if (receiver() !== undefined || obj.receiver() !== obj) return 14;
  if (encode(encodeURIComponent) !== "a%2Fb" || encodeURIComponent !== globalThis.encodeURIComponent) return 15;
  const host = typeof Buffer === "function" ? Buffer : undefined;
  if (host !== undefined || typeof missing !== "undefined") return 1;
  try { Buffer; return 11; }
  catch (e) { if (!(e instanceof ReferenceError)) return 12; }
  let effects = 0;
  try { missing = ++effects; return 2; }
  catch (e) { if (!(e instanceof ReferenceError) || effects !== 1) return 3; }
  globalThis.rows = [1];
  const saved = rows;
  rows = [2];
  saved[0] = undefined;
  if (rows[0] !== 2 || saved[0] !== undefined) return 4;
  globalThis.n = 4;
  if (n++ !== 4 || ++n !== 6 || globalThis.n !== 6) return 5;
  delete globalThis.n;
  try { n; return 6; }
  catch (e) { if (!(e instanceof ReferenceError)) return 7; }
  try { n = n; return 8; }
  catch (e) { if (!(e instanceof ReferenceError)) return 9; }
  Object.defineProperty(globalThis, "selfAssignment", {
    get() { ++effects; return 4; },
    set(value) { effects += value; },
    configurable: true
  });
  return (selfAssignment = selfAssignment) === 4 && effects === 6 ? 0 : 10;
}
"#;
    assert_eq!(
        Program::checked(source, "names.js").outcome("run", &[]),
        (0.0, 0)
    );
}

#[test]
fn abrupt_expressions_evaluate_operands_once_and_unwind_to_the_nearest_handler() {
    let source = r#"
export function run() {
  let n = 0;
  const fixed = 1;
  try { fixed = ++n; return 1; }
  catch (e) { if (!(e instanceof TypeError) || fixed !== 1 || n !== 1) return 2; }
  class C { remove(key) { delete super[key()]; } }
  try { new C().remove(() => ++n); return 3; }
  catch (e) { if (!(e instanceof ReferenceError) || n !== 2) return 4; }
  try { new Symbol(++n, ++n); return 5; }
  catch (e) { if (!(e instanceof TypeError) || n !== 4) return 6; }
  function stop() { throw 42; }
  try { new Math(stop(), ++n); return 7; }
  catch (e) { if (e !== 42 || n !== 4) return 8; }
  function parse() {
    eval("'use strict'; arguments = 1;");
    class Unreached {}
  }
  try { parse(); return 9; }
  catch (e) { if (!(e instanceof SyntaxError)) return 10; }
  function initialize(x = (++n, later), later = 1) { return x; }
  try { initialize(); return 11; }
  catch (e) { if (!(e instanceof ReferenceError)) return 12; }
  if (initialize(3) !== 3 || n !== 5) return 13;
  async function* pending({head = stop(), tail = ++n}) { yield head; }
  try { pending({}); return 14; }
  catch (e) { return e === 42 && n === 5 ? 0 : 15; }
}
"#;
    assert_eq!(
        Program::checked(source, "abrupt.js").outcome("run", &[]),
        (0.0, 0)
    );
}

#[test]
fn caught_record_preserves_its_method_property_read_failure() {
    let source = r#"
export function run() {
  const receiver = { value: 1, toString() { return this.value[0].length; } };
  let failures = 0;
  try { receiver.toString(); } catch (e) { if (e instanceof TypeError) failures++; }
  try {
    try { throw receiver; } catch (reason) { String(reason); }
  } catch (e) { if (e instanceof TypeError) failures++; }
  return failures === 2 ? 0 : 1;
}
"#;
    assert_eq!(
        Program::checked(source, "dynamic-throw.ts").outcome("run", &[]),
        (0.0, 0)
    );
}

#[derive(ComponentType, Lift, Debug, PartialEq, Eq)]
#[component(record)]
struct Failure {
    name: String,
    message: String,
}

#[test]
fn initialization_and_native_failures_use_declared_results() -> Result<()> {
    let engine = Engine::default();
    let init_wit = "package test:initialization; world app { record failure {name:string,message:string} export run:func()->result<f64,failure>; }";
    let init_source = "function setup():number{throw new RangeError('initialization failed');} const state=setup(); export function run(){return state;}";
    let init_component = Standard.component(init_wit, "app", "initialization.ts", init_source)?;
    let (mut store, instance) = crate::world::instantiate(&engine, &init_component)?;
    let run = instance.get_typed_func::<(), (Result<f64, Failure>,)>(&mut store, "run")?;
    for _ in 0..3 {
        let (error,) = run.call(&mut store, ())?;
        assert_eq!(
            error,
            Err(Failure {
                name: "RangeError".into(),
                message: "initialization failed".into()
            })
        );
    }

    let native_wit = "package test:errors; world boundary { record failure {name:string,message:string} export run:func(which:f64)->result<string,failure>; }";
    let native_source = r#"
        interface Pair { z: number; missing?: number }
        function boom() { throw new RangeError('never returns'); return { a: 1, b: [2] }; }
        export function run(which: number) {
            const locked: Pair = { z: 7 };
            if (which === 0) new Date(NaN).toISOString();
            if (which === 1) new TextDecoder('invalid');
            if (which === 2) new TextDecoder('utf-8', { fatal: true }).decode(new Uint8Array([255]));
            if (which === 3) String.fromCodePoint(1114112);
            if (which === 4) new Uint8Array(-1);
            if (which === 5) Temporal.Instant.from('bad');
            if (which === 6) atob('!');
            if (which === 7) Object.defineProperty(locked, 'z', { value: 9, writable: false });
            if (which === 8) Object.defineProperty(locked, 'missing', { value: 3 });
            if (which === 9) {
                const values = [1, 2];
                Object.setPrototypeOf(values, values);
            }
            const Constructor: any = Date;
            if (which === 10) new Constructor();
            if (which === 11) Temporal.PlainDate.from('2024-01-01').add({ hours: 1 });
            if (which === 12) { const { a, b: [c], ...rest } = boom(); return `${a}${c}${rest}`; }
            if (which === 13) new DataView(new ArrayBuffer(4)).getUint32(2);
            if (which === 14) new Uint8Array(2).set([1, 2, 3]);
            if (which === 15) {
                const error = new Error("before");
                Promise.resolve("after").then(message => { error.message = message; });
                throw error;
            }
            return 'unexpected success';
        }
    "#;
    let native_component =
        Standard.component(native_wit, "boundary", "native.ts", native_source)?;
    let (mut store, instance) = crate::world::instantiate(&engine, &native_component)?;
    let run = instance.get_typed_func::<(f64,), (Result<String, Failure>,)>(&mut store, "run")?;
    for (which, name, message) in [
        (0.0, "RangeError", "Invalid time value"),
        (1.0, "RangeError", "Unsupported text encoding"),
        (
            2.0,
            "TypeError",
            "The encoded data was not valid for encoding utf-8",
        ),
        (3.0, "RangeError", "Invalid code point 1114112"),
        (4.0, "RangeError", "Invalid typed array length"),
        (5.0, "RangeError", "Invalid time value for Temporal"),
        (6.0, "InvalidCharacterError", "Invalid character"),
        (
            7.0,
            "TypeError",
            "Cannot define a read-only or accessor declared field",
        ),
        (
            8.0,
            "TypeError",
            "Cannot define a read-only or accessor declared field",
        ),
        (9.0, "TypeError", "Cyclic __proto__ value"),
        (
            10.0,
            "TypeError",
            "Date.now() needs the WIT world to import wasi:clocks/system-clock@0.3.0",
        ),
        (
            11.0,
            "RangeError",
            "Temporal durations with time fields are not supported; use years, months, weeks, or days",
        ),
        (12.0, "RangeError", "never returns"),
        (
            13.0,
            "RangeError",
            "Offset is outside the bounds of the DataView",
        ),
        (14.0, "RangeError", "offset is out of bounds"),
        (15.0, "Error", "after"),
    ] {
        assert_eq!(
            run.call(&mut store, (which,))?.0,
            Err(Failure {
                name: name.into(),
                message: message.into()
            }),
            "which={which}"
        );
    }

    // An undefined result where the WIT type takes none throws a `TypeError`, as a JavaScript
    // component's binding does.
    let absent_wit =
        "package test:absent; world boundary { export lookup:func(key:string)->string; }";
    let absent_source = "const table=new Map([['k','v']]); export function lookup(key:string){return table.get(key);}";
    let absent_component =
        Standard.component(absent_wit, "boundary", "absent.ts", absent_source)?;
    let (mut store, instance) = crate::world::instantiate(&engine, &absent_component)?;
    let lookup = instance.get_typed_func::<(&str,), (String,)>(&mut store, "lookup")?;
    assert_eq!(lookup.call(&mut store, ("k",))?.0, "v");
    assert!(lookup.call(&mut store, ("missing",)).is_err());
    Ok(())
}

struct HttpFailure(wasmtime_wasi_http::Error);
impl WasiHttpHooks for HttpFailure {
    fn send_request(
        &mut self,
        _: http::Request<WasiBody>,
        _: Option<wasmtime_wasi_http::RequestOptions>,
        _: wasi_host::HttpFuture,
    ) -> wasi_host::ResponseFuture {
        let error = std::mem::replace(&mut self.0, wasmtime_wasi_http::Error::ConnectionRefused);
        Box::new(async { Err(error) })
    }
}
type Host = wasi_host::Host<HttpFailure>;

fn compile_component(source: &str, wit: &str) -> Result<(Engine, Component, Linker<Host>)> {
    let bytes = MemoryChecked.component(wit, "boundary", "errors.ts", source)?;
    let engine = crate::engine::async_engine()?;
    let component = Component::new(&engine, bytes)?;
    let linker = wasi_host::linker(&engine)?;
    Ok((engine, component, linker))
}

async fn instantiate_compiled(
    engine: &Engine,
    component: &Component,
    linker: &Linker<Host>,
) -> Result<(Store<Host>, Instance, output_capture::MemoryOutput)> {
    let output = output_capture::MemoryOutput::new(8192);
    let host = wasi_host::Host::new(WasiCtx::builder().stderr(output.clone()).build())
        .with_hooks(HttpFailure(wasmtime_wasi_http::Error::ConnectionRefused));
    let mut store = wasi_host::store(engine, host);
    let instance = linker.instantiate_async(&mut store, component).await?;
    Ok((store, instance, output))
}

#[tokio::test(flavor = "current_thread")]
async fn uncaught_values_and_fetch_errors_preserve_boundaries() -> Result<()> {
    let source = r#"
        async function fail(which: number) {
            if (which === 0) throw new Error('broken');
            if (which === 1) throw new TypeError('invalid');
            if (which === 2) throw new RangeError('range');
            if (which === 3) throw new ReferenceError('reference');
            if (which === 4) throw new SyntaxError('syntax');
            if (which === 5) throw 'text\0雪';
            if (which === 6) throw false;
            if (which === 7) throw undefined;
            if (which === 8) throw null;
            if (which === 9) throw 42;
            if (which === 10) {
                try { await fetch('http://refused.invalid/'); } catch (e) {}
                throw new Error('later failure');
            }
            if (which === 12) atob('!');
            await Promise.all([fetch('http://refused.invalid/doc.json')]);
            return 'unexpected success';
        }
        export async function uncaught(which: number) { return fail(which); }
        export async function categories() {
            const pending = fetch('http://refused.invalid/doc.json');
            try { await pending; } catch (original) {
                try { await pending; } catch (e) {
                    if (e !== original || !(e instanceof TypeError)) throw new Error('identity lost');
                    return e.name + '|' + e.message + '|' + e.cause.code + '|' + e.cause.url;
                }
            }
            return 'unexpected success';
        }
        export async function reuse(fail: boolean) {
            if (!fail) return 'recovered';
            await Promise.all([fetch('http://refused.invalid/doc.json'), fetch('http://refused.invalid/other.json')]);
            return 'unexpected success';
        }
    "#;
    let wit = "package test:errors; world boundary {
        import wasi:http/client@0.3.0;
        import wasi:cli/stderr@0.3.0;
        record failure { name: string, message: string }
        export uncaught: async func(which: f64) -> string;
        export categories: async func() -> string;
        export reuse: async func(fail: bool) -> result<string, failure>;
    }";
    let (engine, component, linker) = compile_component(source, wit)?;
    for (which, expected) in [
        (0.0, "Error: broken"),
        (1.0, "TypeError: invalid"),
        (2.0, "RangeError: range"),
        (3.0, "ReferenceError: reference"),
        (4.0, "SyntaxError: syntax"),
        (5.0, "text\0雪"),
        (6.0, "false"),
        (7.0, "undefined"),
        (8.0, "null"),
        (9.0, "42"),
        (10.0, "Error: later failure"),
        (
            11.0,
            "TypeError: fetch failed: connection-refused: http://refused.invalid/doc.json",
        ),
        (12.0, "InvalidCharacterError: Invalid character"),
    ] {
        let (mut store, instance, output) =
            instantiate_compiled(&engine, &component, &linker).await?;
        let uncaught = instance.get_typed_func::<(f64,), (String,)>(&mut store, "uncaught")?;
        let result = tokio::time::timeout(
            Duration::from_secs(5),
            uncaught.call_async(&mut store, (which,)),
        )
        .await?;
        assert!(result.is_err(), "which={which}");
        assert_eq!(
            String::from_utf8(output.contents().to_vec())?,
            format!("Uncaught {expected}\n"),
            "which={which}"
        );
    }

    let (mut store, instance, output) = instantiate_compiled(&engine, &component, &linker).await?;
    let categories = instance.get_typed_func::<(), (String,)>(&mut store, "categories")?;
    use wasmtime_wasi_http::Error as HttpError;
    for (error, category) in [
        (HttpError::DnsTimeout, "DNS-timeout"),
        (HttpError::ConnectionRefused, "connection-refused"),
        (HttpError::HttpRequestDenied, "HTTP-request-denied"),
        (HttpError::InternalError(None), "internal-error"),
    ] {
        store.data_mut().hooks.0 = error;
        let result = categories.call_async(&mut store, ()).await;
        assert!(
            result.is_ok(),
            "{result:?}; stderr={}",
            String::from_utf8_lossy(&output.contents())
        );
        assert_eq!(
            result?.0,
            format!(
                "TypeError|fetch failed: {category}: http://refused.invalid/doc.json|{category}|http://refused.invalid/doc.json"
            )
        );
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty());
    }

    let reuse =
        instance.get_typed_func::<(bool,), (Result<String, Failure>,)>(&mut store, "reuse")?;
    for fail in [true, false].into_iter().cycle().take(20) {
        let result = tokio::time::timeout(
            Duration::from_secs(5),
            reuse.call_async(&mut store, (fail,)),
        )
        .await??
        .0;
        if fail {
            let error = result.unwrap_err();
            assert_eq!(error.name, "TypeError");
            assert!(
                error
                    .message
                    .starts_with("fetch failed: connection-refused: http://refused.invalid/"),
                "{error:?}"
            );
        } else {
            assert_eq!(result, Ok("recovered".into()));
        }
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty());
    }
    assert!(output.contents().is_empty());
    Ok(())
}
