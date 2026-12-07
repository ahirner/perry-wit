import { handle as __perryUserHandle } from "__PERRY_HTTP_ENTRY__";
import {
  Fields as __WasiFields,
  Request as __WasiRequest,
  Response as __WasiResponse,
  type ErrorCode as __WasiErrorCode,
  type Scheme as __WasiScheme,
} from "wasi:http/types@0.3.0";

type __HandlerScheme =
  | { tag: "http" }
  | { tag: "https" }
  | { tag: "other"; val: string };

function __convertScheme(scheme: __WasiScheme | null): __HandlerScheme | null {
  if (scheme === null) return null;
  if (scheme.tag === "HTTP") return { tag: "http" };
  if (scheme.tag === "HTTPS") return { tag: "https" };
  return { tag: "other", val: scheme.val };
}

async function __readBody(stream: ReadableStream<Uint8Array>): Promise<Uint8Array> {
  const chunks: Uint8Array[] = [];
  let total = 0;
  for await (const chunk of stream) {
    if (chunk.length > 0) {
      chunks.push(chunk);
      total += chunk.length;
    }
  }
  if (chunks.length === 0) return new Uint8Array(0);
  if (chunks.length === 1) return chunks[0];
  const out = new Uint8Array(total);
  let offset = 0;
  for (let i = 0; i < chunks.length; i++) {
    out.set(chunks[i], offset);
    offset += chunks[i].length;
  }
  return out;
}

async function __awaitTransmission(
  done: Promise<{ ok: true } | { ok: false; error: __WasiErrorCode }>,
): Promise<void> {
  try {
    await done;
  } catch {}
}

export async function handlerHandle(
  request: __WasiRequest,
): Promise<{ ok: true; value: __WasiResponse } | { ok: false; error: __WasiErrorCode }> {
  try {
    const method = request.getMethod();
    const scheme = __convertScheme(request.getScheme());
    const authority = request.getAuthority();
    const pathWithQuery = request.getPathWithQuery();
    const reqHeaders = request.getHeaders();
    const headers = reqHeaders.copyAll();
    reqHeaders[Symbol.dispose]();
    const consumed = __WasiRequest.consumeBody(
      request,
      Promise.resolve({ ok: true }),
    );
    const body = await __readBody(consumed[0]);
    const trailers = await consumed[1];
    if (trailers.ok && trailers.value !== null) {
      trailers.value[Symbol.dispose]();
    }
    if (!trailers.ok) {
      throw new TypeError("terminated");
    }
    const response = await __perryUserHandle({
      method,
      scheme,
      authority,
      pathWithQuery,
      headers,
      body,
    });
    const status = response.status;
    if (status < 100 || status > 599 || (status | 0) !== status) {
      throw new RangeError("Invalid status code");
    }
    const outHeaders = new __WasiFields();
    for (let i = 0; i < response.headers.length; i++) {
      const pair = response.headers[i];
      try {
        outHeaders.append(pair[0], pair[1]);
      } catch {
        outHeaders[Symbol.dispose]();
        throw new TypeError("Invalid header: " + pair[0]);
      }
    }
    const contents =
      response.body.length === 0 ? null : new Response(response.body).body;
    const created = __WasiResponse.new(
      outHeaders,
      contents,
      Promise.resolve({ ok: true, value: null }),
    );
    const outResponse = created[0];
    try {
      outResponse.setStatusCode(status);
    } catch {
      outResponse[Symbol.dispose]();
      throw new RangeError("Invalid status code");
    }
    __awaitTransmission(created[1]);
    return { ok: true, value: outResponse };
  } catch (err) {
    return {
      ok: false,
      error: { tag: "internal-error", val: String(err) },
    };
  }
}
