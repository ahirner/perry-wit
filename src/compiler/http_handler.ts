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

async function __awaitTransmission(
  done: Promise<{ ok: true } | { ok: false; error: __WasiErrorCode }>,
): Promise<void> {
  try {
    await done;
  } catch {}
}

function __buildResponse(
  status: number,
  headers: [string, Uint8Array][],
  body: Uint8Array,
): __WasiResponse {
  if (status < 100 || status > 599 || (status | 0) !== status) {
    throw new RangeError("Invalid status code");
  }
  const outHeaders = new __WasiFields();
  for (let i = 0; i < headers.length; i++) {
    const pair = headers[i];
    try {
      outHeaders.append(pair[0], pair[1]);
    } catch {
      outHeaders[Symbol.dispose]();
      throw new TypeError("Invalid header: " + pair[0]);
    }
  }
  const contents = body.length === 0 ? null : new Response(body).body;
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
  return outResponse;
}

export async function handlerHandle(
  request: __WasiRequest,
): Promise<
  | { ok: true; value: __WasiResponse }
  | {
      ok: false;
      error: { tag: "internal-error"; val: string | null } | { tag: "connection-terminated" };
    }
> {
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
    const body = await new Response(consumed[0]).bytes();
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
    return {
      ok: true,
      value: __buildResponse(response.status, response.headers, response.body),
    };
  } catch (err) {
    return {
      ok: false,
      error: { tag: "internal-error", val: String(err) },
    };
  }
}
