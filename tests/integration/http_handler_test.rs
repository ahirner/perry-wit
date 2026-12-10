//! `perry:http-handler` programs served through `wasmtime-wasi-http`'s P3 `Service` with the
//! request shapes a server such as `wasmtime serve` produces: origin-form targets without a
//! scheme or authority, bodiless requests and several headers.
use crate::{
    engine::async_engine,
    wasi_host::{self, Host},
};
use anyhow::{Context, Result, anyhow};
use bytes::Bytes;
use http_body_util::{BodyExt, Full};
use std::path::Path;
use wasmtime::component::Component;

/// Compile `source` against the `perry:http-handler` world the SDK documents.
fn handler_named(identity: &str, source: &str) -> Result<Vec<u8>> {
    let (resolve, package) = perry_wit::component::wit::resolve_wit(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("wit/http-handler"),
    )?;
    let world = resolve.select_world(&[package], Some("handler"))?;
    let compiled = perry_wit::compile_for_world(source, identity, &resolve, world, true)?;
    Ok(compiled
        .component
        .ok_or_else(|| anyhow!("component output"))?
        .bytes)
}

fn handler(source: &str) -> Result<Vec<u8>> {
    handler_named("handler.ts", source)
}

/// Send `requests` to one instance in order; the status and body of each response, or 500 and
/// the error code the handler returned.
async fn exchange(
    component: &[u8],
    requests: Vec<http::Request<Full<Bytes>>>,
) -> Result<Vec<(u16, Vec<u8>)>> {
    let engine = async_engine()?;
    let component = Component::new(&engine, component)?;
    let mut store = wasi_host::store(&engine, Host::default());
    let linker = wasi_host::linker(&engine)?;
    let service = wasmtime_wasi_http::p3::bindings::Service::instantiate_async(
        &mut store, &component, &linker,
    )
    .await?;
    let mut responses = Vec::new();
    for request in requests {
        let (request, completed) = wasmtime_wasi_http::p3::Request::from_http(
            wasmtime_wasi_http::default_hooks(),
            request,
        );
        let (tx_done, rx_done) = tokio::sync::oneshot::channel();
        let response = store
            .run_concurrent(async |accessor| -> Result<(u16, Vec<u8>)> {
                // A server such as `wasmtime serve` answers an error code with status 500.
                let response = match service.handle(accessor, request).await? {
                    Ok(response) => response,
                    Err(code) => {
                        let _ = tx_done.send(true);
                        return Ok((500, format!("{code:?}").into_bytes()));
                    }
                };
                let response = accessor.with(|mut store| {
                    response.into_http(&mut store, async move {
                        tokio::task::yield_now().await;
                        let _ = tx_done.send(true);
                        Ok(())
                    })
                })?;
                let status = response.status().as_u16();
                let body = Vec::from(response.into_body().collect().await?.to_bytes());
                completed.await?;
                assert!(
                    rx_done
                        .await
                        .context("response transmission acknowledgement was cancelled early")?,
                );
                Ok((status, body))
            })
            .await??;
        responses.push(response);
    }
    Ok(responses)
}

fn request(method: &str, uri: &str, body: &'static [u8]) -> Result<http::Request<Full<Bytes>>> {
    Ok(http::Request::builder()
        .method(method)
        .uri(uri)
        .header("user-agent", "curl/8.0")
        .header("accept", "*/*")
        .body(Full::new(Bytes::from_static(body)))?)
}

/// Origin-form and absolute targets, with and without bodies, reach the handler intact, and a
/// throwing request answers 500 while the instance keeps serving.
#[tokio::test(flavor = "current_thread")]
async fn handler_serves_origin_form_and_bodiless_requests() -> Result<()> {
    let component = handler(
        r#"
import type { Request, Response } from "./handler-types/world";

const encoder = new TextEncoder();

export function handle(request: Request): Response {
  const path = request.pathWithQuery ?? "/";
  if (path === "/fail") throw new Error("handler failed");
  if (path === "/throw-object") {
    throw { message: "user object", toString() { return this.message; } };
  }
  if (path === "/bad-status") {
    return { status: 678, headers: [], body: new Uint8Array(0) };
  }
  if (path === "/bad-header") {
    return { status: 200, headers: [["bad name", encoder.encode("x")]], body: new Uint8Array(0) };
  }
  const scheme = request.scheme === null ? "none" : request.scheme.tag;
  const authority = request.authority ?? "none";
  return {
    status: 200,
    headers: [["content-type", encoder.encode("text/plain")]],
    body: encoder.encode(
      request.method.tag + " " + scheme + " " + authority + " " + path + " " +
        String(request.headers.length) + " " + String(request.body.length),
    ),
  };
}
"#,
    )?;
    let responses = exchange(
        &component,
        vec![
            request("GET", "/hello?x=1", b"")?,
            request("POST", "/submit", b"body")?,
            request("PURGE", "/cache", b"")?,
            request("GET", "/fail", b"")?,
            request("GET", "/throw-object", b"")?,
            request("GET", "/bad-status", b"")?,
            request("GET", "/bad-header", b"")?,
            request("GET", "http://example.test/absolute", b"")?,
        ],
    )
    .await?;
    let text = responses
        .into_iter()
        .map(|(status, body)| Ok((status, String::from_utf8(body).context("utf-8 body")?)))
        .collect::<Result<Vec<_>>>()?;
    assert_eq!(
        text,
        [
            (200, "get none none /hello?x=1 2 0".to_owned()),
            (200, "post none none /submit 2 4".to_owned()),
            (200, "other none none /cache 2 0".to_owned()),
            (
                500,
                r#"ErrorCode::InternalError(Some("Error: handler failed"))"#.to_owned(),
            ),
            (
                500,
                r#"ErrorCode::InternalError(Some("user object"))"#.to_owned()
            ),
            (
                500,
                r#"ErrorCode::InternalError(Some("RangeError: Invalid status code"))"#.to_owned(),
            ),
            (
                500,
                r#"ErrorCode::InternalError(Some("TypeError: Invalid header: bad name"))"#
                    .to_owned(),
            ),
            (200, "get http example.test /absolute 2 0".to_owned()),
        ]
    );
    // Entry paths with `/./` segments or the adapter's default filename still resolve cleanly.
    let async_source = r#"
import type { Request, Response } from "./handler-types/world";

const encoder = new TextEncoder();

export async function handle(request: Request): Promise<Response> {
  const path = await Promise.resolve(request.pathWithQuery ?? "/");
  return {
    status: 202,
    headers: [["x-mode", encoder.encode("async")]],
    body: encoder.encode("async:" + path),
  };
}
"#;
    for entry in ["/tmp/./main.ts", "__perry_http_handler.ts"] {
        let async_component = handler_named(entry, async_source)?;
        let async_responses = exchange(&async_component, vec![request("GET", "/ok", b"")?]).await?;
        assert_eq!(async_responses, [(202, b"async:/ok".to_vec())]);
    }
    Ok(())
}

/// Direct TypeScript implementation of `wasi:http/handler@0.3.0` over `wasi:http/types@0.3.0`
/// resources, futures, and writable byte streams (Item 5 acceptance).
#[tokio::test(flavor = "current_thread")]
async fn direct_wasi_http_handler_over_resources_and_futures() -> Result<()> {
    let wit = r#"
package test:http-direct;
world direct-handler {
  include wasi:cli/imports@0.3.0;
  import wasi:http/types@0.3.0;
  export wasi:http/handler@0.3.0;
}
"#;
    let source = r#"
import {
  Fields,
  Request as WasiRequest,
  Response as WasiResponse,
  type ErrorCode,
} from "wasi:http/types@0.3.0";

const encoder = new TextEncoder();
const decoder = new TextDecoder();

async function awaitTransmission(
  done: Promise<{ ok: true } | { ok: false; error: ErrorCode }>,
): Promise<void> {
  try {
    await done;
  } catch {}
}

export async function handlerHandle(request: WasiRequest) {
  const method = request.getMethod();
  const path = request.getPathWithQuery() ?? "/";
  const reqHeaders = request.getHeaders();
  const headerPairs = reqHeaders.copyAll();
  reqHeaders[Symbol.dispose]();
  const [bodyStream, trailersFuture] = WasiRequest.consumeBody(
    request,
    Promise.resolve({ ok: true }),
  );
  let bodyText = "";
  for await (const chunk of bodyStream) {
    bodyText += decoder.decode(chunk);
  }
  const trailers = await trailersFuture;
  if (trailers.ok && trailers.value !== null) {
    trailers.value[Symbol.dispose]();
  }
  const headers = new Fields();
  headers.append("content-type", encoder.encode("text/plain"));
  const payload = encoder.encode(
    method.tag + " " + path + " " + String(headerPairs.length) + " " + bodyText,
  );
  const contents = payload.length === 0 ? null : new Response(payload).body;
  const created = WasiResponse.new(
    headers,
    contents,
    Promise.resolve({ ok: true, value: null }),
  );
  const response = created[0];
  response.setStatusCode(201);
  awaitTransmission(created[1]);
  return response;
}
"#;
    let component =
        crate::world::Compiler::Standard.component(wit, "direct-handler", "direct.ts", source)?;
    let responses = exchange(
        &component,
        vec![
            request("GET", "/hello?x=1", b"")?,
            request("POST", "/echo", b"world")?,
        ],
    )
    .await?;
    let text = responses
        .into_iter()
        .map(|(status, body)| Ok((status, String::from_utf8(body).context("utf-8 body")?)))
        .collect::<Result<Vec<_>>>()?;
    assert_eq!(
        text,
        [
            (201, "get /hello?x=1 2 ".to_owned()),
            (201, "post /echo 2 world".to_owned()),
        ]
    );
    Ok(())
}
