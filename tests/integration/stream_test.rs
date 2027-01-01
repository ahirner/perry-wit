//! `stream<u8>` export arguments as `ReadableStream<Uint8Array>`: reads that keep their chunks
//! get fresh objects, reads whose chunks die before the next read reuse one buffer (leases,
//! `perry_codegen::lease`), and both see the same bytes.
use crate::world::Compiler::{MemoryChecked, Standard};
use anyhow::{Context, Result};
use wasmtime::{
    Store,
    component::{Linker, StreamReader},
};
use wasmtime_wasi::WasiCtx;

use crate::wasi_host::{self, Host};
use crate::{engine::async_engine, output_capture};

#[tokio::test(flavor = "current_thread")]
async fn imported_byte_stream_reads_through_a_stdout_anchor() -> Result<()> {
    let bytes = Standard.component(
        "package test:input;
         interface input { open: func() -> stream<u8>; }
         world app { import wasi:cli/stdout@0.3.0; import input; export run: async func() -> result<f64>; }",
        "app", "input.ts",
        "import { open } from 'test:input/input';
         export async function run() { let total = 0; for await (const chunk of open()) {
             for (let i = 0; i < chunk.length; i++) total += chunk[i];
         } return total; }",
    )?;
    let engine = async_engine()?;
    let component = wasmtime::component::Component::new(&engine, bytes)?;
    let mut linker = Linker::new(&engine);
    linker
        .instance("test:input/input")?
        .func_wrap("open", |store, ()| {
            Ok((StreamReader::new(store, vec![2u8, 3, 7])?,))
        })?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate_async(&mut store, &component).await?;
    let run = instance.get_typed_func::<(), (std::result::Result<f64, ()>,)>(&mut store, "run")?;
    assert_eq!(run.call_async(&mut store, ()).await?.0, Ok(12.0));
    Ok(())
}

struct BlockedRead {
    acknowledged: std::sync::Arc<std::sync::atomic::AtomicBool>,
    dropped: std::sync::Arc<std::sync::atomic::AtomicBool>,
}
impl Drop for BlockedRead {
    fn drop(&mut self) {
        self.dropped
            .store(true, std::sync::atomic::Ordering::SeqCst);
    }
}
impl wasmtime::component::StreamProducer<()> for BlockedRead {
    type Item = u8;
    type Buffer = Option<u8>;
    fn poll_produce<'a>(
        self: std::pin::Pin<&mut Self>,
        _: &mut std::task::Context<'_>,
        _: wasmtime::StoreContextMut<'a, ()>,
        _: wasmtime::component::Destination<'a, u8, Option<u8>>,
        finish: bool,
    ) -> std::task::Poll<wasmtime::Result<wasmtime::component::StreamResult>> {
        if finish {
            self.acknowledged
                .store(true, std::sync::atomic::Ordering::SeqCst);
            std::task::Poll::Ready(Ok(wasmtime::component::StreamResult::Cancelled))
        } else {
            std::task::Poll::Pending
        }
    }
}

#[tokio::test(flavor = "current_thread")]
async fn pending_reads_acknowledge_cancellation_before_dropping_stream() -> Result<()> {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    let bytes = Standard.component(
        "package test:detached; world run {export run:async func(input:stream<u8>, mode:u32)->result<u32>;}",
        "run",
        "detached.ts",
        r#"
export async function run(input:ReadableStream<Uint8Array>, mode:number) {
  if(mode===4||mode===5){
    const reader=input.getReader({mode:"byob"});
    const first=reader.read(new Uint8Array(4));
    const second=reader.read(new Uint8Array(4));
    try{
      if(mode===4) await Promise.all([first,second,Promise.reject(new Error('stop'))]);
      else await Promise.all([first,Promise.reject(new Error('stop'))]);
    }catch{}
    return 7;
  }
  if(mode===6){
    const r1:ReadableStreamDefaultReader=input.getReader({});
    r1.releaseLock();
    const r2:ReadableStreamDefaultReader=input.getReader(null);
    r2.releaseLock();
    const r3:ReadableStreamDefaultReader=input.getReader({mode:undefined});
    r3.releaseLock();
    const opts={mode:undefined};
    const r4:ReadableStreamDefaultReader=input.getReader(opts);
    r4.releaseLock();
    let invalid=false;
    try{input.getReader({mode:"other"});}catch(e){invalid=e instanceof TypeError;}
    if(!invalid)throw 1;
    const r5:ReadableStreamDefaultReader=input.getReader(undefined);
    const pending=r5.read();
    await r5.cancel();
    const result=await pending;
    if(!result.done)throw 1;
    r5.releaseLock();
    return 7;
  }
  const reader=input.getReader();const pending=reader.read();
  if(mode===1){await reader.cancel();const result=await pending;if(!result.done)throw 1;}
  if(mode===2){reader.releaseLock();try{await pending;throw 1;}catch(e){if(!(e instanceof TypeError))throw e;}}
  if(mode===3){try{await Promise.all([pending,Promise.reject(new Error('stop'))]);}catch{}}
  return 7;
}
"#,
    )?;
    let engine = async_engine()?;
    let component = wasmtime::component::Component::new(&engine, bytes)?;
    for mode in [0, 1, 2, 3, 4, 5, 6] {
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_async(&mut store, &component)
            .await?;
        let run = instance
            .get_typed_func::<(StreamReader<u8>, u32), (std::result::Result<u32, ()>,)>(
                &mut store, "run",
            )?;
        let acknowledged = Arc::new(AtomicBool::new(false));
        let dropped = Arc::new(AtomicBool::new(false));
        let input = StreamReader::new(
            &mut store,
            BlockedRead {
                acknowledged: acknowledged.clone(),
                dropped: dropped.clone(),
            },
        )?;
        let result = tokio::time::timeout(
            std::time::Duration::from_secs(5),
            run.call_async(&mut store, (input, mode)),
        )
        .await?;
        if mode == 0 || mode == 5 {
            assert!(
                result?.0.is_err(),
                "unresolved detached read must fail the task"
            );
        } else {
            assert_eq!(result?.0.unwrap(), 7);
        }
        assert!(acknowledged.load(Ordering::SeqCst), "mode={mode}");
        assert!(dropped.load(Ordering::SeqCst), "mode={mode}");
    }
    Ok(())
}

const WIT: &str = r#"
package test:streams;
world streams {
  include wasi:cli/imports@0.3.0;
  export kept: async func(input: stream<u8>) -> f64;
  export leased: async func(input: stream<u8>) -> f64;
  export iterated: async func(input: stream<u8>, stop: bool) -> f64;
  export interrupted: async func(input: stream<u8>) -> result<f64, string>;
}
"#;

const SOURCE: &str = r#"
export async function iterated(input: ReadableStream<Uint8Array>, stop: boolean) {
  let total = 0;
  let index = 0;
  for await (const bytes of input) {
    index++;
    if (stop) break;
    for (let i = 0; i < bytes.length; i++) total += bytes[i] * index;
    continue;
  }
  if (input.locked) throw 9;
  return total;
}
export async function interrupted(input: ReadableStream<Uint8Array>) {
  try {
    for await (const bytes of input) { if (bytes.length > 0) throw "stopped"; }
  } catch (error) { if (input.locked) throw "locked"; throw error; }
  return 0;
}
// Every chunk stays reachable: each read needs its own buffer.
export async function kept(input: ReadableStream<Uint8Array>) {
  const reader = input.getReader();
  const chunks: Uint8Array[] = [];
  let result = await reader.read();
  while (!result.done) {
    const bytes = result.value;
    if (bytes === undefined) throw 1;
    chunks.push(bytes);
    result = await reader.read();
  }
  reader.releaseLock();
  let sum = 0;
  for (let c = 0; c < chunks.length; c++) {
    const chunk = chunks[c];
    if (chunk === undefined) throw 2;
    for (let i = 0; i < chunk.length; i++) { const b = chunk[i]; if (b !== undefined) sum += b * (c + 1); }
  }
  return sum;
}

// Each chunk is dead before the next read: one buffer serves the whole stream.
export async function leased(input: ReadableStream<Uint8Array>) {
  const reader = input.getReader();
  let sum = 0;
  let index = 1;
  let result = await reader.read();
  while (!result.done) {
    const bytes = result.value;
    if (bytes === undefined) throw 1;
    const tail = bytes.subarray(1);
    const head = bytes[0];
    if (head !== undefined) sum += head * index;
    for (let i = 0; i < tail.length; i++) { const b = tail[i]; if (b !== undefined) sum += b * index; }
    index++;
    result = await reader.read();
  }
  reader.releaseLock();
  return sum;
}
"#;

#[tokio::test(flavor = "current_thread")]
async fn kept_and_leased_chunks_read_the_same_bytes() -> Result<()> {
    let bytes = Standard.component(WIT, "streams", "streams.ts", SOURCE)?;
    let (mut store, instance) = wasi_host::instantiate(
        &async_engine()?,
        &bytes,
        // One page: the leased reader must not keep a chunk per read.
        Host::default().with_memory_limit(1 << 16),
    )
    .await?;
    let kept = instance.get_typed_func::<(StreamReader<u8>,), (f64,)>(&mut store, "kept")?;
    let leased = instance.get_typed_func::<(StreamReader<u8>,), (f64,)>(&mut store, "leased")?;
    let iterated =
        instance.get_typed_func::<(StreamReader<u8>, bool), (f64,)>(&mut store, "iterated")?;
    let interrupted = instance
        .get_typed_func::<(StreamReader<u8>,), (std::result::Result<f64, String>,)>(
            &mut store,
            "interrupted",
        )?;

    // Chunks arrive 8192 bytes at a time; weights tell their order apart.
    let weighted = |bytes: &[u8]| -> f64 {
        bytes
            .chunks(8192)
            .enumerate()
            .map(|(i, c)| {
                c.iter()
                    .map(|&b| f64::from(b) * (i + 1) as f64)
                    .sum::<f64>()
            })
            .sum()
    };
    let small: Vec<u8> = (0..20_000u32).map(|i| (i * 7 + i / 300) as u8).collect();
    let expected = weighted(&small);
    let input = StreamReader::new(&mut store, small)?;
    assert_eq!(
        kept.call_async(&mut store, (input,))
            .await
            .map_err(anyhow::Error::from)
            .context("retained chunks")?
            .0,
        expected
    );
    // 2 MiB through 64 KiB of memory.
    let large: Vec<u8> = (0..(2u32 << 20))
        .map(|i| (i * 13 + i / 8192) as u8)
        .collect();
    for _ in 0..2 {
        let input = StreamReader::new(&mut store, large.clone())?;
        assert_eq!(
            leased.call_async(&mut store, (input,)).await?.0,
            weighted(&large)
        );
        assert!(store.data().table.is_empty(), "host resources leaked");
    }
    let input = StreamReader::new(&mut store, large.clone())?;
    assert_eq!(
        iterated.call_async(&mut store, (input, false)).await?.0,
        weighted(&large)
    );
    let input = StreamReader::new(&mut store, large.clone())?;
    assert_eq!(iterated.call_async(&mut store, (input, true)).await?.0, 0.0);
    let input = StreamReader::new(&mut store, large)?;
    assert_eq!(
        interrupted.call_async(&mut store, (input,)).await?.0,
        Err("stopped".into())
    );
    store.assert_concurrent_state_empty();
    assert!(store.data().table.is_empty(), "host resources leaked");
    Ok(())
}

/// The plain build of this program is the `web.streams.byob_reader` conformance contract; here
/// forced collection and poisoning run while transferred buffers and writes are in flight.
#[tokio::test(flavor = "current_thread")]
async fn byob_reads_and_acknowledged_writes_reuse_one_page() -> Result<()> {
    let source = r#"
    import {Writable} from 'node:stream';
    export async function run(input:ReadableStream<Uint8Array>) {
        const reader=input.getReader({mode:"byob"});
        const writer=Writable.toWeb(process.stdout).getWriter();
        let buffer=new Uint8Array(8196);buffer[0]=19;buffer[8195]=23;let count=0;
        while(true) {
            const result=await reader.read(buffer.subarray(2,8194),{min:8192});
            const bytes=result.value;if(bytes===undefined)throw 1;
            buffer=new Uint8Array(bytes.buffer);
            if(buffer[0]!==19 || buffer[8195]!==23)throw 2;
            if(bytes.length>0) {
                const pending=writer.write(bytes);await pending;await pending;count+=bytes.length;
            }
            if(result.done)break;
        }
        writer.releaseLock();reader.releaseLock();return count;
    }
    "#;
    let component = MemoryChecked.component(
        "package test:echo; world echo { include wasi:cli/imports@0.3.0; export run:async func(input:stream<u8>)->f64; }",
        "echo",
        "echo.ts",
        source,
    )?;
    let bytes: Vec<u8> = (0..4 * 1024 * 1024)
        .map(|i| (i * 37 + i / 251) as u8)
        .collect();
    let output = output_capture::MemoryOutput::new(bytes.len() * 3);
    let (mut store, instance) = wasi_host::instantiate(
        &async_engine()?,
        &component,
        Host::new(WasiCtx::builder().stdout(output.clone()).build()).with_memory_limit(65536),
    )
    .await?;
    let run = instance.get_typed_func::<(StreamReader<u8>,), (f64,)>(&mut store, "run")?;
    for _ in 0..3 {
        let input = StreamReader::new(&mut store, bytes.clone())?;
        assert_eq!(
            run.call_async(&mut store, (input,)).await?.0,
            bytes.len() as f64
        );
        store.assert_concurrent_state_empty();
        assert!(store.data().table.is_empty());
    }
    assert_eq!(output.contents().as_ref(), bytes.repeat(3));
    Ok(())
}

#[tokio::test(flavor = "current_thread")]
async fn wit_futures_and_outbound_streams_survive_post_return_and_drops() -> Result<()> {
    use wasmtime::component::{
        FutureConsumer, FutureProducer, FutureReader, Source, StreamConsumer, StreamResult,
    };

    struct TakeFuture<T>(Option<tokio::sync::oneshot::Sender<Option<T>>>);
    impl<T> Drop for TakeFuture<T> {
        fn drop(&mut self) {
            if let Some(tx) = self.0.take() {
                let _ = tx.send(None);
            }
        }
    }
    impl<D: 'static, T: Send + Sync + Unpin + wasmtime::component::Lift + 'static> FutureConsumer<D>
        for TakeFuture<T>
    {
        type Item = T;
        fn poll_consume(
            mut self: std::pin::Pin<&mut Self>,
            _: &mut std::task::Context<'_>,
            store: wasmtime::StoreContextMut<'_, D>,
            mut source: Source<'_, T>,
            finish: bool,
        ) -> std::task::Poll<wasmtime::Result<()>> {
            if finish {
                return std::task::Poll::Ready(Ok(()));
            }
            let mut slot = None;
            source.read(store, &mut slot)?;
            if let Some(tx) = self.0.take() {
                let _ = tx.send(slot);
            }
            std::task::Poll::Ready(Ok(()))
        }
    }

    struct CollectBytes {
        buf: Vec<u8>,
        tx: Option<tokio::sync::oneshot::Sender<Vec<u8>>>,
    }
    impl Drop for CollectBytes {
        fn drop(&mut self) {
            if let Some(tx) = self.tx.take() {
                let _ = tx.send(std::mem::take(&mut self.buf));
            }
        }
    }
    impl StreamConsumer<()> for CollectBytes {
        type Item = u8;
        fn poll_consume(
            mut self: std::pin::Pin<&mut Self>,
            _: &mut std::task::Context<'_>,
            store: wasmtime::StoreContextMut<'_, ()>,
            mut source: Source<'_, u8>,
            finish: bool,
        ) -> std::task::Poll<wasmtime::Result<StreamResult>> {
            if finish {
                return std::task::Poll::Ready(Ok(StreamResult::Cancelled));
            }
            let mut chunk = Vec::with_capacity(4096);
            source.read(store, &mut chunk)?;
            self.buf.extend_from_slice(&chunk);
            std::task::Poll::Ready(Ok(StreamResult::Completed))
        }
    }

    struct CancellableFuture(Option<tokio::sync::oneshot::Sender<bool>>);
    impl Drop for CancellableFuture {
        fn drop(&mut self) {
            if let Some(tx) = self.0.take() {
                let _ = tx.send(false);
            }
        }
    }
    impl FutureProducer<()> for CancellableFuture {
        type Item = String;
        fn poll_produce(
            mut self: std::pin::Pin<&mut Self>,
            _: &mut std::task::Context<'_>,
            _: wasmtime::StoreContextMut<'_, ()>,
            finish: bool,
        ) -> std::task::Poll<wasmtime::Result<Option<String>>> {
            if finish {
                if let Some(tx) = self.0.take() {
                    let _ = tx.send(true);
                }
                std::task::Poll::Ready(Ok(None))
            } else {
                std::task::Poll::Pending
            }
        }
    }

    let wit = r#"
package test:futures;
interface host {
  sink: func(out: future<u32>);
}
world boundary {
  import host;
  record reply { value: future<u32> }
  record unit-reply { done: future, outcome: future<result> }
  export put: func(name: string) -> u32;
  export measure: async func(input: future<string>, mode: u32) -> result<reply, string>;
  export ping: async func(done: future) -> result<unit-reply, string>;
  export echo-stream: async func(input: stream<u8>, copy: bool) -> result<stream<u8>, string>;
}
"#;
    let source = r#"
import { sink } from "test:futures/host";

async function scaledLength(input: Promise<string>): Promise<number> {
  const text = await input;
  return text.length * 10;
}

export async function measure(
  input: Promise<string>,
  mode: number,
): Promise<{ value: Promise<number> }> {
  if (mode === 1) {
    return { value: Promise.reject(new Error("dropped")) };
  }
  if (mode === 2) {
    return { value: Promise.resolve(77) };
  }
  const deferred = scaledLength(input);
  sink(deferred);
  const text = await input;
  await deferred;
  return { value: Promise.resolve(text.length) };
}

export async function ping(done: Promise<void>) {
  await done;
  return { done: Promise.resolve(), outcome: Promise.resolve({ ok: true }) };
}

export function put(name: string) {
  const kept: Record<string, string> = {};
  kept[name] = name;
  return kept[name].length;
}

export async function echoStream(
  input: ReadableStream<Uint8Array>,
  copy: boolean,
): Promise<ReadableStream<Uint8Array>> {
  if (!copy) {
    return input;
  }
  const chunks: Uint8Array[] = [];
  let total = 0;
  for await (const chunk of input) {
    chunks.push(chunk);
    total += chunk.length;
  }
  const out = new Uint8Array(total);
  let offset = 0;
  for (let i = 0; i < chunks.length; i++) {
    out.set(chunks[i], offset);
    offset += chunks[i].length;
  }
  const stream = new Response(out).body;
  if (stream === null) throw new Error("missing body");
  return stream;
}
"#;
    #[derive(wasmtime::component::ComponentType, wasmtime::component::Lift)]
    #[component(record)]
    struct Reply {
        value: FutureReader<u32>,
    }
    #[derive(wasmtime::component::ComponentType, wasmtime::component::Lift)]
    #[component(record)]
    struct UnitReply {
        done: FutureReader<()>,
        outcome: FutureReader<std::result::Result<(), ()>>,
    }

    let bytes = MemoryChecked.component(wit, "boundary", "futures.ts", source)?;
    let engine = async_engine()?;
    let component = wasmtime::component::Component::new(&engine, bytes)?;
    let sink_value = std::sync::Arc::new(std::sync::Mutex::new(
        None::<tokio::sync::oneshot::Receiver<Option<u32>>>,
    ));
    let sink_slot = sink_value.clone();
    let mut linker = Linker::new(&engine);
    linker.instance("test:futures/host")?.func_wrap(
        "sink",
        move |mut store, (future,): (FutureReader<u32>,)| {
            let (tx, rx) = tokio::sync::oneshot::channel();
            future.pipe(&mut store, TakeFuture(Some(tx)))?;
            *sink_slot.lock().unwrap() = Some(rx);
            Ok(())
        },
    )?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate_async(&mut store, &component).await?;
    let measure = instance
        .get_typed_func::<(FutureReader<String>, u32), (std::result::Result<Reply, String>,)>(
            &mut store, "measure",
        )?;
    let ping = instance
        .get_typed_func::<(FutureReader<()>,), (std::result::Result<UnitReply, String>,)>(
            &mut store, "ping",
        )?;
    let echo = instance
        .get_typed_func::<(StreamReader<u8>, bool), (std::result::Result<StreamReader<u8>, String>,)>(
            &mut store,
            "echo-stream",
        )?;

    // 1. Async input future<string> + deferred pending Promise lowered to sink(future<u32>) -> post-return future<u32>
    let (result, sunk) = store
        .run_concurrent(async |accessor| -> Result<(Option<u32>, Option<u32>)> {
            let input = accessor.with(|mut s| {
                FutureReader::new(&mut s, async {
                    tokio::task::yield_now().await;
                    Ok::<_, wasmtime::Error>("hello!".to_owned())
                })
            })?;
            let (reply,) = measure.call_concurrent(accessor, (input, 0)).await?;
            let reply = reply.map_err(|e| anyhow::anyhow!(e))?;
            let (tx, rx) = tokio::sync::oneshot::channel();
            accessor.with(|mut s| reply.value.pipe(&mut s, TakeFuture(Some(tx))))?;
            let value = rx.await?;
            let sink_rx = sink_value.lock().unwrap().take().expect("sink called");
            Ok((value, sink_rx.await?))
        })
        .await??;
    assert_eq!(result, Some(6));
    assert_eq!(sunk, Some(60));
    store.assert_concurrent_state_empty();

    // 2. Unawaited pending input future<string> + host closing reply.value without reading:
    // exercises both READ_CLOSE cancellation and outbound future.write DROPPED completion.
    let cancelled = store
        .run_concurrent(async |accessor| -> Result<bool> {
            let (tx, rx) = tokio::sync::oneshot::channel();
            let input =
                accessor.with(|mut s| FutureReader::new(&mut s, CancellableFuture(Some(tx))))?;
            let (reply,) = measure.call_concurrent(accessor, (input, 2)).await?;
            let mut reply = reply.map_err(|e| anyhow::anyhow!(e))?;
            accessor.with(|mut s| reply.value.close(&mut s))?;
            Ok(rx.await?)
        })
        .await??;
    assert!(cancelled);
    store.assert_concurrent_state_empty();

    // 3. Unit future -> unit future
    let pinged = store
        .run_concurrent(async |accessor| {
            let done = accessor
                .with(|mut s| FutureReader::new(&mut s, async { Ok::<_, wasmtime::Error>(()) }))?;
            let (reply,) = ping.call_concurrent(accessor, (done,)).await?;
            let reply = reply.map_err(|e| anyhow::anyhow!(e))?;
            let (tx, rx) = tokio::sync::oneshot::channel();
            accessor.with(|mut s| reply.done.pipe(&mut s, TakeFuture(Some(tx))))?;
            let (outcome, settled) = tokio::sync::oneshot::channel();
            accessor.with(|mut s| reply.outcome.pipe(&mut s, TakeFuture(Some(outcome))))?;
            let received = (rx.await?, settled.await?);
            tokio::task::yield_now().await;
            anyhow::Ok(received)
        })
        .await??;
    assert_eq!(pinged, (Some(()), Some(Ok(()))));
    store.assert_concurrent_state_empty();

    // 4. Outbound stream<u8>: both direct forwarding (copy=false) and snapshot copy (copy=true)
    let payload: Vec<u8> = (0..20_000).map(|i| (i * 13) as u8).collect();
    for copy in [false, true] {
        let data = payload.clone();
        let received = store
            .run_concurrent(async |accessor| -> Result<Vec<u8>> {
                let input = accessor.with(|mut s| StreamReader::new(&mut s, data))?;
                let (out,) = echo.call_concurrent(accessor, (input, copy)).await?;
                let out = out.map_err(|e| anyhow::anyhow!(e))?;
                let (tx, rx) = tokio::sync::oneshot::channel();
                accessor.with(|mut s| {
                    out.pipe(
                        &mut s,
                        CollectBytes {
                            buf: Vec::new(),
                            tx: Some(tx),
                        },
                    )
                })?;
                Ok(rx.await?)
            })
            .await??;
        assert_eq!(received, payload, "copy={copy}");
        store.assert_concurrent_state_empty();
    }

    // 5. Rejected Promise lowered to non-fallible future<u32> drops the write end without writing,
    // which traps per the Component Model future contract.
    let err = store
        .run_concurrent(async |accessor| -> Result<()> {
            let input = accessor.with(|mut s| {
                FutureReader::new(&mut s, async { Ok::<_, wasmtime::Error>("x".to_owned()) })
            })?;
            let _ = measure.call_concurrent(accessor, (input, 1)).await?;
            Ok(())
        })
        .await
        .map_err(anyhow::Error::from)
        .and_then(|r| r)
        .expect_err("rejected Promise must trap on future.drop-writable");
    assert!(
        format!("{err:#}").contains("cannot drop future write end without first writing a value"),
        "unexpected error: {err:#}"
    );

    // 6. Sync export returning a future or stream is rejected at compile time (P1-1), while
    // bare `async func() -> future<u32>`, `future<list<u8>>` string inputs, and named `stream<u8>`
    // aliases all generate valid SDK declarations and compile cleanly (P2-7/8/9).
    let sync_err = Standard
        .component(
            "package test:sync-future; world bad { export f: func() -> future<u32>; }",
            "bad",
            "bad.ts",
            "export function f(): Promise<number> { return Promise.resolve(1); }",
        )
        .expect_err("sync export returning future must fail");
    assert!(
        format!("{sync_err:#}").contains("async exports"),
        "unexpected sync diagnostic: {sync_err:#}"
    );
    let sdk_wit = r#"
package test:sdk-futures;
interface host {
  send-bytes: func(p: future<list<u8>>);
  send-outcome: func(p: future<result<option<bool>, string>>);
}
world shapes {
  import host;
  type body = stream<u8>;
  export bare: async func() -> future<u32>;
  export pass-body: async func(b: body) -> body;
}
"#;
    let (sdk_resolve, sdk_pkg) = perry_wit::component::wit::resolve_source("shapes.wit", sdk_wit)?;
    let sdk_world = sdk_resolve.select_world(&[sdk_pkg], Some("shapes"))?;
    let sdk_files = perry_frontend::sdk::declarations(&sdk_resolve, sdk_world)?;
    let world_dts = sdk_files
        .iter()
        .find(|d| d.name == "world.d.ts")
        .map(|d| String::from_utf8_lossy(&d.contents).into_owned())
        .unwrap_or_default();
    assert!(
        world_dts.contains("export type Body = ReadableStream<Uint8Array>;"),
        "missing Body stream alias in world.d.ts:\n{world_dts}"
    );
    assert!(
        !world_dts.contains("Promise<Promise<"),
        "double-wrapped Promise in world.d.ts:\n{world_dts}"
    );
    let shapes_bytes = Standard.component(
        sdk_wit,
        "shapes",
        "shapes.ts",
        r#"
import { sendBytes, sendOutcome } from "test:sdk-futures/host";
export async function bare(): Promise<number> {
  try {
    sendBytes(Promise.resolve("ok"));
    sendOutcome(Promise.resolve({ok:true,value:null}));
    sendOutcome(Promise.resolve({ok:true,value:true}));
    const row: { ok: boolean, value?: boolean | null, error?: string } = {ok:true,value:null,error:"changed"};
    const shared = Promise.resolve(row);
    row.ok = false;
    sendOutcome(Promise.resolve(row));
    sendOutcome(shared);
    if ((await shared).ok) return 0;
  } catch {}
  return 42;
}
export async function passBody(b: ReadableStream<Uint8Array>): Promise<ReadableStream<Uint8Array>> {
  return b;
}
"#,
    )?;
    let shapes_component = wasmtime::component::Component::new(&engine, shapes_bytes)?;
    let bytes_seen = std::sync::Arc::new(std::sync::Mutex::new(
        None::<tokio::sync::oneshot::Receiver<Option<Vec<u8>>>>,
    ));
    let bytes_slot = bytes_seen.clone();
    let mut shapes_linker = Linker::new(&engine);
    shapes_linker.instance("test:sdk-futures/host")?.func_wrap(
        "send-bytes",
        move |mut store, (f,): (FutureReader<Vec<u8>>,)| {
            let (tx, rx) = tokio::sync::oneshot::channel();
            f.pipe(&mut store, TakeFuture(Some(tx)))?;
            *bytes_slot.lock().unwrap() = Some(rx);
            Ok(())
        },
    )?;
    let outcomes = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let output = outcomes.clone();
    shapes_linker.instance("test:sdk-futures/host")?.func_wrap(
        "send-outcome",
        move |mut store, (future,): (FutureReader<std::result::Result<Option<bool>, String>>,)| {
            let (tx, rx) = tokio::sync::oneshot::channel();
            future.pipe(&mut store, TakeFuture(Some(tx)))?;
            output.lock().unwrap().push(rx);
            Ok(())
        },
    )?;
    let mut shapes_store = Store::new(&engine, ());
    let shapes_inst = shapes_linker
        .instantiate_async(&mut shapes_store, &shapes_component)
        .await?;
    let bare = shapes_inst.get_typed_func::<(), (FutureReader<u32>,)>(&mut shapes_store, "bare")?;
    let (bare_val, sent_bytes) = shapes_store
        .run_concurrent(async |accessor| -> Result<(Option<u32>, Option<Vec<u8>>)> {
            let (out,) = bare.call_concurrent(accessor, ()).await?;
            let (tx, rx) = tokio::sync::oneshot::channel();
            accessor.with(|mut s| out.pipe(&mut s, TakeFuture(Some(tx))))?;
            let val = rx.await?;
            let bytes_rx = bytes_seen
                .lock()
                .unwrap()
                .take()
                .expect("send-bytes called");
            let bytes = bytes_rx.await?;
            let mut rows = std::mem::take(&mut *outcomes.lock().unwrap()).into_iter();
            assert_eq!(rows.next().unwrap().await?, Some(Ok(None)));
            assert_eq!(rows.next().unwrap().await?, Some(Ok(Some(true))));
            for _ in 0..2 {
                assert_eq!(rows.next().unwrap().await?, Some(Err("changed".to_owned())));
            }
            assert!(rows.next().is_none());
            // The pipe reports its payload before Wasmtime dispatches the write acknowledgements.
            tokio::time::timeout(std::time::Duration::from_secs(3), async {
                use wasmtime::AsContextMut;
                while accessor
                    .with(|mut store| store.as_context_mut().concurrent_state_table_size())
                    != 0
                {
                    tokio::task::yield_now().await;
                }
            })
            .await?;
            Ok((val, bytes))
        })
        .await??;
    assert_eq!(bare_val, Some(42));
    assert_eq!(sent_bytes.as_deref(), Some(b"ok".as_slice()));
    shapes_store.assert_concurrent_state_empty();

    // 7. Cross-task shared pending Promise (P1-6), downstream reader drop while waiting on a
    // pending Promise (P1-5), and rollback of an earlier stream when a later argument throws (P1-10).
    let edge_wit = r#"
package test:future-edges;
interface host {
  resource token;
  acquire: func() -> token;
  inspect: func(value: borrow<token>) -> u32;
  pair: func(owner: token, a: stream<u8>, sent: future<u32>, b: stream<u8>);
}
world edges {
  import host;
  use host.{token};
  record token-batch { value: future<list<option<token>>> }
  export batch: async func() -> result<token-batch, string>;
  record box-u32 { value: future<u32> }
  export publish: async func(input: future<u32>) -> result<box-u32, string>;
  export share: async func() -> result<box-u32, string>;
  export rollback-pair: async func() -> result<u32, string>;
}
"#;
    let edge_src = r#"
import { acquire, inspect, pair } from "test:future-edges/host";
export async function batch() { return { value: Promise.resolve([acquire(), null, acquire()]) }; }
let shared: Promise<number> | undefined = undefined;
export async function publish(input: Promise<number>): Promise<{ value: Promise<number> }> {
  shared = input;
  return { value: input };
}
export async function share(): Promise<{ value: Promise<number> }> {
  if (shared === undefined) return { value: Promise.resolve(0) };
  return { value: shared };
}
export async function rollbackPair(): Promise<number> {
  const s1 = new Response(new Uint8Array([37, 2, 3])).body;
  const s2 = new Response(new Uint8Array([4, 5, 6])).body;
  if (s1 === null || s2 === null) return 0;
  const reader = s2.getReader();
  const owner = acquire();
  try {
    pair(owner, s1, Promise.resolve(7), s2);
    return 0;
  } catch {
    reader.releaseLock();
    const rr = s1.getReader();
    const item = await rr.read();
    return inspect(owner) + item.value[0];
  }
}
"#;
    #[derive(wasmtime::component::ComponentType, wasmtime::component::Lift)]
    #[component(record)]
    struct BoxU32 {
        value: FutureReader<u32>,
    }
    #[derive(wasmtime::component::ComponentType, wasmtime::component::Lift)]
    #[component(record)]
    struct TokenBatch {
        value: FutureReader<Vec<Option<Resource<Token>>>>,
    }
    let edge_bytes = MemoryChecked.component(edge_wit, "edges", "edges.ts", edge_src)?;
    let edge_comp = wasmtime::component::Component::new(&engine, edge_bytes)?;
    let mut edge_linker = Linker::new(&engine);
    struct Token;
    use wasmtime::component::{Resource, ResourceType};
    let mut host = edge_linker.instance("test:future-edges/host")?;
    host.resource("token", ResourceType::host::<Token>(), |mut store, _| {
        *store.data_mut() += 1;
        Ok(())
    })?;
    host.func_wrap("acquire", |_, ()| Ok((Resource::<Token>::new_own(5),)))?;
    host.func_wrap("inspect", |_, (value,): (Resource<Token>,)| {
        Ok((value.rep(),))
    })?;
    host.func_wrap(
        "pair",
        |_,
         _: (
            Resource<Token>,
            StreamReader<u8>,
            FutureReader<u32>,
            StreamReader<u8>,
        )|
         -> wasmtime::Result<()> { panic!("locked stream reached host") },
    )?;
    let mut edge_store = Store::new(&engine, 0u32);
    let edge_inst = edge_linker
        .instantiate_async(&mut edge_store, &edge_comp)
        .await?;
    let publish = edge_inst
        .get_typed_func::<(FutureReader<u32>,), (std::result::Result<BoxU32, String>,)>(
            &mut edge_store,
            "publish",
        )?;
    let share = edge_inst
        .get_typed_func::<(), (std::result::Result<BoxU32, String>,)>(&mut edge_store, "share")?;
    let rollback_pair = edge_inst.get_typed_func::<(), (std::result::Result<u32, String>,)>(
        &mut edge_store,
        "rollback-pair",
    )?;

    // Dropping the future before reading the batch disposes both nested owned handles.
    let batch = edge_inst.get_typed_func::<(), (std::result::Result<TokenBatch, String>,)>(
        &mut edge_store,
        "batch",
    )?;
    edge_store
        .run_concurrent(async |accessor| -> Result<()> {
            let (value,) = batch.call_concurrent(accessor, ()).await?;
            let mut value = value.map_err(|e| anyhow::anyhow!(e))?;
            accessor.with(|mut store| value.value.close(&mut store))?;
            tokio::time::timeout(std::time::Duration::from_secs(3), async {
                while accessor.with(|mut store| *store.data_mut()) < 2 {
                    tokio::task::yield_now().await;
                }
            })
            .await?;
            Ok(())
        })
        .await??;
    assert_eq!(*edge_store.data(), 2);
    edge_store.assert_concurrent_state_empty();

    // A locked stream cancels the unsent future and restores both the snapshot and the owner.
    let rolled = edge_store
        .run_concurrent(async |accessor| -> Result<u32> {
            rollback_pair
                .call_concurrent(accessor, ())
                .await?
                .0
                .map_err(|e| anyhow::anyhow!(e))
        })
        .await??;
    assert_eq!(rolled, 42);
    edge_store.assert_concurrent_state_empty();

    // Two overlapping exports return the same pending Promise; closing one reader early while
    // pending does not hang, and the other reader receives the value cleanly.
    let (tx_in, rx_in) = tokio::sync::oneshot::channel::<u32>();
    let shared_val = edge_store
        .run_concurrent(async |accessor| -> Result<Option<u32>> {
            let input = accessor.with(|mut s| {
                FutureReader::new(&mut s, async move {
                    Ok::<_, wasmtime::Error>(rx_in.await.unwrap())
                })
            })?;
            let first = publish
                .call_concurrent(accessor, (input,))
                .await?
                .0
                .map_err(|e| anyhow::anyhow!(e))?;
            let mut second = share
                .call_concurrent(accessor, ())
                .await?
                .0
                .map_err(|e| anyhow::anyhow!(e))?;
            // Close the second export's reader while the shared promise is still pending (P1-5).
            accessor.with(|mut s| second.value.close(&mut s))?;
            // Now settle the shared promise and read the first export's future (P1-6).
            let _ = tx_in.send(123);
            let (tx_out, rx_out) = tokio::sync::oneshot::channel();
            accessor.with(|mut s| first.value.pipe(&mut s, TakeFuture(Some(tx_out))))?;
            let out = rx_out.await?;
            tokio::task::yield_now().await;
            Ok(out)
        })
        .await??;
    assert_eq!(shared_val, Some(123));
    edge_store.assert_concurrent_state_empty();

    // 8. Bare output futures publish before input settles, per-export sync transfer checks ignore
    // unrelated async exports, async future imports flatten to one await, await invokes guest
    // thenables, and empty option<stream<u8>> returns preserve detached-work diagnostics.
    assert!(
        Standard
            .component(
                r#"package test:sync-mixed;
                interface host { sink: func(x: future<u32>); }
                world mixed { import host; export run: func() -> u32; export unrelated: async func() -> u32; }"#,
                "mixed",
                "mixed.ts",
                r#"import { sink } from "test:sync-mixed/host";
                export function run(): number { sink(Promise.resolve(42)); return 7; }
                export async function unrelated(): Promise<number> { return 1; }"#,
            )
            .is_err(),
        "synchronous export must reject future transfers even when another export is async"
    );

    let extra_wit = r#"
package test:future-extra;
interface host {
  type reading = future<u32>;
  value: async func() -> reading;
  sleep: async func() -> u32;
}
world extra {
  import wasi:cli/stderr@0.3.0;
  import host;
  export forward-bare: async func(input: future<u32>) -> future<u32>;
  export read-async-future: async func() -> result<u32, string>;
  export await-thenable: async func() -> result<string, string>;
  export response-stream-errors: async func() -> result<string, string>;
  export discard-payload: func(x: result<string, string>) -> bool;
  export empty-detached: async func() -> result<option<stream<u8>>, string>;
}
"#;
    let extra_src = r#"
import { value, sleep, type Reading } from "test:future-extra/host";
export async function forwardBare(input: Promise<number>): Promise<number> {
  return input;
}
export async function readAsyncFuture(): Promise<number> {
  const pending: Reading = value();
  return pending.then(n => n + 1);
}
let thenableLog = "";
async function consumeDynamic(x: unknown) { return await x; }
async function consumeThenable() {
  await { then(resolve: (x: number) => void) { thenableLog += "t"; resolve(1); } };
}
export async function awaitThenable(): Promise<string> {
  thenableLog = "";
  const p = consumeThenable();
  thenableLog += "c";
  await p;
  const nested = await {
    then(resolve: (x: { then(f: (n: number) => void): void }) => void) {
      resolve({ then(f: (n: number) => void) { f(3); } });
    }
  };
  const x = { v: 9 };
  Object.defineProperty(x, "then", {
    get() {
      thenableLog += "g";
      return function(resolve: (n: number) => void, reject: (e: string) => void) {
        thenableLog += "i";
        resolve(this.v);
        reject("too late");
        throw "also too late";
      };
    }
  });
  const pending = consumeDynamic(x);
  thenableLog += "c";
  const dyn = await pending;
  const failed = {};
  Object.defineProperty(failed, "then", {
    get() { thenableLog += "e"; throw "getter"; }
  });
  let reason = "";
  try { await failed; } catch (e) { reason = String(e); }
  return thenableLog + ":" + String(nested) + ":" + String(dyn) + ":" + reason;
}
export async function responseStreamErrors(): Promise<string> {
  const s1 = new Response(new Uint8Array([7])).body;
  if (s1 === null) return "null1";
  const r1 = s1.getReader();
  let lockedErr = "ok";
  try {
    new Response(s1);
  } catch (e) {
    lockedErr = "sync:" + e.name;
  }
  r1.releaseLock();
  const s2 = new Response("X").body;
  if (s2 === null) return "null2";
  const r2 = s2.getReader();
  await r2.read();
  r2.releaseLock();
  let disturbedErr = "ok";
  try {
    new Response(s2);
  } catch (e) {
    disturbedErr = "sync:" + e.name;
  }
  const response = new Response(s1);
  const alias = response;
  const bytes = await alias.bytes();
  return lockedErr + ":" + disturbedErr + ":" + String(bytes[0]);
}
export function discardPayload(x: { ok: true; value: string } | { ok: false; error: string }): boolean {
  return x.ok;
}
export async function emptyDetached(): Promise<ReadableStream<Uint8Array> | null> {
  const _pending = sleep();
  return null;
}
"#;
    let extra_bytes = MemoryChecked.component(extra_wit, "extra", "extra.ts", extra_src)?;
    let extra_comp = wasmtime::component::Component::new(&engine, extra_bytes)?;
    let mut extra_linker = wasi_host::linker(&engine)?;
    let mut host_inst = extra_linker.instance("test:future-extra/host")?;
    host_inst.func_wrap_concurrent("value", |accessor, (): ()| {
        Box::pin(async move {
            let fut = accessor.with(|mut s| {
                FutureReader::new(&mut s, async { Ok::<_, wasmtime::Error>(41u32) })
            })?;
            Ok((fut,))
        })
    })?;
    host_inst.func_wrap_concurrent("sleep", |_, (): ()| {
        Box::pin(std::future::pending::<wasmtime::Result<(u32,)>>())
    })?;
    let mut extra_store = wasi_host::store(&engine, wasi_host::Host::default());
    let extra_inst = extra_linker
        .instantiate_async(&mut extra_store, &extra_comp)
        .await?;
    let forward_bare = extra_inst.get_typed_func::<(FutureReader<u32>,), (FutureReader<u32>,)>(
        &mut extra_store,
        "forward-bare",
    )?;
    let (early_handle, delivered) = extra_store
        .run_concurrent(async |a| -> Result<(bool, Option<u32>)> {
            let (tx, rx) = tokio::sync::oneshot::channel::<u32>();
            let input = a.with(|mut s| {
                FutureReader::new(&mut s, async move {
                    Ok::<_, wasmtime::Error>(rx.await.unwrap())
                })
            })?;
            let call = forward_bare.call_concurrent(a, (input,));
            tokio::pin!(call);
            let before = tokio::time::timeout(std::time::Duration::from_secs(1), &mut call).await;
            let (early, output) = match before {
                Ok(res) => (true, res?.0),
                Err(_) => {
                    let _ = tx.send(77);
                    return Ok((false, None));
                }
            };
            let _ = tx.send(77);
            let (tx_out, rx_out) = tokio::sync::oneshot::channel();
            a.with(|mut s| output.pipe(&mut s, TakeFuture(Some(tx_out))))?;
            let val = rx_out.await?;
            tokio::task::yield_now().await;
            Ok((early, val))
        })
        .await??;
    assert!(
        early_handle,
        "bare future export must return handle before input settles"
    );
    assert_eq!(delivered, Some(77));
    extra_store.assert_concurrent_state_empty();

    let read_async_future = extra_inst.get_typed_func::<(), (std::result::Result<u32, String>,)>(
        &mut extra_store,
        "read-async-future",
    )?;
    let (val,) = read_async_future.call_async(&mut extra_store, ()).await?;
    assert_eq!(val, Ok(42));

    let await_thenable = extra_inst.get_typed_func::<(), (std::result::Result<String, String>,)>(
        &mut extra_store,
        "await-thenable",
    )?;
    let (val,) = await_thenable.call_async(&mut extra_store, ()).await?;
    assert_eq!(val.as_deref(), Ok("ctgcie:3:9:getter"));

    let response_stream_errors = extra_inst
        .get_typed_func::<(), (std::result::Result<String, String>,)>(
            &mut extra_store,
            "response-stream-errors",
        )?;
    let (val,) = response_stream_errors
        .call_async(&mut extra_store, ())
        .await?;
    assert_eq!(val.as_deref(), Ok("sync:TypeError:sync:TypeError:7"));

    let discard_payload = extra_inst
        .get_typed_func::<(std::result::Result<String, String>,), (bool,)>(
            &mut extra_store,
            "discard-payload",
        )?;
    for _ in 0..128 {
        assert!(
            discard_payload
                .call_async(&mut extra_store, (Ok("a".repeat(65536)),))
                .await?
                .0
        );
    }
    let peak = extra_store.data().memory.peak;
    assert!(
        peak < 1_048_576,
        "discarded result payload leaked canonical memory (peak {peak})"
    );

    let empty_detached = extra_inst
        .get_typed_func::<(), (std::result::Result<Option<StreamReader<u8>>, String>,)>(
            &mut extra_store,
            "empty-detached",
        )?;
    let (res,) = empty_detached.call_async(&mut extra_store, ()).await?;
    assert_eq!(
        res.err().as_deref(),
        Some("Unresolved detached work at task boundary; pending operations cancelled")
    );
    extra_store.assert_concurrent_state_empty();
    Ok(())
}
