declare function abort_signal(controller: AbortController): AbortSignal;
declare function abort_abort(signal: AbortSignal): void;
declare function abort_aborted(signal: AbortSignal): boolean;
declare function decoder_fatal(decoder: TextDecoder): boolean;
declare function decoder_ignore_bom(decoder: TextDecoder): boolean;
declare function exception_view(error: unknown): any;
declare function exception_cause(error: unknown): any;
declare function exception_message(error: unknown): string;
declare function exception_name(error: unknown): string;
declare function exception_stack(error: unknown): any;
declare function fetch(url: string, method: string, headers: Headers, body: Uint8Array | undefined, text: boolean): Promise<Response>;
declare function textFields(source: unknown): boolean;
declare function appendTextFields(headers: Headers, source: unknown): void;
declare function fetch_status_text(text: string): string | undefined;
declare function headers_new(): Headers;
declare function headers_copy(headers: Headers): Headers;
declare function headers_append(headers: Headers, name: string, value: string): void;
declare function headers_delete(headers: Headers, name: string): void;
declare function headers_get(headers: Headers, name: string): string | null;
declare function headers_has(headers: Headers, name: string): boolean;
declare function headers_set(headers: Headers, name: string, value: string): void;
declare function params_get(params: URLSearchParams, name: string): string | null;
declare function params_get_all(params: URLSearchParams, name: string): string[];
declare function read_done(result: ReadableStreamReadResult): boolean;
declare function read_value(result: ReadableStreamReadResult): Uint8Array | undefined;
declare function readable_cancel(stream: ReadableStream): Promise<void>;
declare function readable_get_byob_reader(stream: ReadableStream): ReadableStreamBYOBReader;
declare function readable_get_reader(stream: ReadableStream): ReadableStreamDefaultReader;
declare function readable_locked(stream: ReadableStream): boolean;
declare function reader_cancel(reader: ReadableStreamDefaultReader | ReadableStreamBYOBReader): Promise<void>;
declare function reader_read(reader: ReadableStreamDefaultReader): Promise<ReadableStreamReadResult>;
declare function reader_read_byob(reader: ReadableStreamBYOBReader, view: Uint8Array, minimum: number): Promise<ReadableStreamReadResult>;
declare function reader_release_lock(reader: ReadableStreamDefaultReader | ReadableStreamBYOBReader): void;
declare function request_body(request: Request): ReadableStream | null;
declare function request_body_used(request: Request): boolean;
declare function request_bytes(request: Request): Promise<Uint8Array>;
declare function request_headers(request: Request): Headers;
declare function request_json(request: Request): Promise<any>;
declare function request_method(request: Request): string;
declare function request_new(url: string, method: string, body: Uint8Array | undefined, text: boolean, headers: Headers): Request;
declare function request_text(request: Request): Promise<string>;
declare function request_url(request: Request): string;
declare function response_body(response: Response): ReadableStream | null;
declare function response_body_used(response: Response): boolean;
declare function response_bytes(response: Response): Promise<Uint8Array>;
declare function response_headers(response: Response): Headers;
declare function response_json(response: Response): Promise<any>;
declare function response_new(body: Uint8Array | undefined, text: boolean, status: number, statusText: string | undefined, headers: Headers): Response;
declare function response_new_stream(body: ReadableStream, status: number, statusText: string | undefined, headers: Headers): Response;
declare function response_ok(response: Response): boolean;
declare function response_status(response: Response): number;
declare function response_status_text(response: Response): string;
declare function response_text(response: Response): Promise<string>;
declare function stats_is_directory(stats: Stats): boolean;
declare function stats_is_file(stats: Stats): boolean;
declare function stats_size(stats: Stats): number;
declare function suppressed_error(error: unknown): any;
declare function suppressed_prior(error: unknown): any;
declare function text_decode(decoder: TextDecoder, bytes: Uint8Array, stream: boolean): string;
declare function text_encode(text: string): Uint8Array;
declare function url_append(params: URLSearchParams, name: string, value: string): void;
declare function url_new(input: string, base: string | undefined): URL;
declare function url_get(url: URL, part: number): string;
declare function url_set_pathname(url: URL, pathname: string): void;
declare function url_search_params(url: URL): URLSearchParams;
declare function writable_get_writer(stream: WritableStream): WritableStreamDefaultWriter;
declare function writable_locked(stream: WritableStream): boolean;
declare function writer_close(writer: WritableStreamDefaultWriter): Promise<void>;
declare function writer_release_lock(writer: WritableStreamDefaultWriter): void;
declare function writer_write(writer: WritableStreamDefaultWriter, bytes: Uint8Array): Promise<void>;

export function statsSize(this: unknown) { return stats_size(this); }
export function statsIsFile(this: unknown) { return stats_is_file(this); }
export function statsIsDirectory(this: unknown) { return stats_is_directory(this); }

export function codecEncoding(this: unknown) { return "utf-8"; }
export function encoderEncode<V>(this: unknown, value: V) { return text_encode(textOr(value, "")); }
export function decoderFatal(this: unknown) { return decoder_fatal(this); }
export function decoderIgnoreBom(this: unknown) { return decoder_ignore_bom(this); }
export function decoderDecode<I, O>(this: unknown, input: I, options: O) { return text_decode(this, input === undefined ? new Uint8Array(0) : input, !!options?.stream); }

export function urlNew<I, B>(input: I, base: B): URL {
  if (arguments.length === 0) throw new TypeError("URL requires an input");
  return url_new(`${input}`, base === undefined ? undefined : `${base}`);
}
export function urlCall(): never { throw new TypeError("Class constructor URL cannot be invoked without 'new'"); }
export function fetchRequest<I, O>(input: I, init: O) {
  const body = init?.body;
  return fetch(`${input}`, textOr(init?.method, "GET"), headersOf(init?.headers), bodyBytes(body), isTextBody(body));
}

function headersOf<S>(source: S): Headers {
  if (source instanceof Headers) return headers_copy(source);
  const headers = headers_new();
  if (source == null) return headers;
  if (textFields(source)) {
    appendTextFields(headers, source);
    return headers;
  }
  if (Array.isArray(source) || json_has_brand(source, "Map")) {
    for (const pair of source) {
      if (pair.length !== 2) throw new TypeError("Each header must be a name and a value");
      headers_append(headers, text(pair[0], []), text(pair[1], []));
    }
    return headers;
  }
  for (const [key, value] of entries(source)) headers_append(headers, key, text(value, []));
  return headers;
}
function isTextBody<B>(body: B): boolean {
  if (typeof body === "string") return true;
  if (body == null || isUint8Array(body)) return false;
  return !(body instanceof ArrayBuffer) && !ArrayBuffer.isView(body);
}
function bodyBytes<B>(body: B): Uint8Array | undefined {
  if (typeof body === "string") return text_encode(body);
  if (body == null) return undefined;
  if (isUint8Array(body)) return body;
  if (json_has_brand(body, "ReadableStream")) throw new TypeError("A request body cannot be a stream");
  if (body instanceof URLSearchParams) throw new TypeError("URLSearchParams bodies are not supported");
  if (body instanceof ArrayBuffer) return new Uint8Array(body);
  if (ArrayBuffer.isView(body)) return new Uint8Array(body.buffer, body.byteOffset, body.byteLength);
  return text_encode(text(body, []));
}

function statusTextOf<T>(value: T): string | undefined {
  return value === undefined ? "" : fetch_status_text(text(value, []));
}

export function headersNew<S>(source: S): Headers { return headersOf(source); }
export function requestNew<I, O>(input: I, init: O): Request {
  const body = init?.body;
  return request_new(`${input}`, textOr(init?.method, "GET"), bodyBytes(body), isTextBody(body), headersOf(init?.headers));
}
export function responseNew<B, I>(body: B, init: I): Response {
  const headers = headersOf(init?.headers);
  const status = numberOr(init?.status, 200);
  const statusText = statusTextOf(init?.statusText);
  if (json_has_brand(body, "ReadableStream")) return response_new_stream(body, status, statusText, headers);
  return response_new(bodyBytes(body), isTextBody(body), status, statusText, headers);
}
export function responseStatic<D, I>(data: D, init: I): Response {
  const json = JSON.stringify(data);
  if (json === undefined) throw new TypeError("Value is not JSON serializable");
  const headers = headersOf(init?.headers);
  if (!headers_has(headers, "content-type")) headers_append(headers, "content-type", "application/json");
  return response_new(text_encode(json), false, numberOr(init?.status, 200), statusTextOf(init?.statusText), headers);
}

export function encodeUriComponent<V>(value: V): string { return encodeURIComponent(text(value, [])); }
export function encodeBase64<V>(value: V): string {
  if (arguments.length === 0) throw new TypeError("btoa requires an argument");
  return btoa(text(value, []));
}
export function decodeBase64<V>(value: V): string {
  if (arguments.length === 0) throw new TypeError("atob requires an argument");
  return atob(text(value, []));
}

export function urlHref(this: unknown) { return url_get(this, 0); }
export function urlProtocol(this: unknown) { return url_get(this, 1); }
export function urlPathname(this: unknown) { return url_get(this, 2); }
export function urlSetPathname<V>(this: unknown, value: V): void { url_set_pathname(this, text(value, [])); }
export function urlUsername(this: unknown) { return url_get(this, 3); }
export function urlPassword(this: unknown) { return url_get(this, 4); }
export function urlHash(this: unknown) { return url_get(this, 5); }
export function urlSearch(this: unknown) { return url_get(this, 6); }
export function urlHost(this: unknown) { return url_get(this, 7); }
export function urlHostname(this: unknown) { return url_get(this, 8); }
export function urlPort(this: unknown) { return url_get(this, 9); }
export function urlOrigin(this: unknown) { return url_get(this, 10); }
export function urlSearchParams(this: unknown) { return url_search_params(this); }
export function searchParamsGet(this: unknown, name: string) { return params_get(this, textOr(name, "undefined")); }
export function searchParamsGetAll(this: unknown, name: string) { return params_get_all(this, textOr(name, "undefined")); }
export function searchParamsAppend(this: unknown, name: string, value: string) { url_append(this, textOr(name, "undefined"), textOr(value, "undefined")); }

export function abortSignal(this: unknown) { return abort_signal(this); }
export function abortAborted(this: unknown) { return abort_aborted(this); }
export function abortAbort(this: unknown) { abort_abort(abort_signal(this)); }

export function suppressedError(this: unknown) {
  const view = exception_view(this);
  return view === undefined ? suppressed_error(this) : view.error;
}
export function suppressedPrior(this: unknown) {
  const view = exception_view(this);
  return view === undefined ? suppressed_prior(this) : view.suppressed;
}
export function exceptionCause(this: unknown) {
  const view = exception_view(this);
  return view === undefined ? exception_cause(this) : view.cause;
}
export function exceptionName(this: unknown): string {
  const view = exception_view(this);
  return view === undefined ? exception_name(this) : view.name;
}
export function exceptionMessage(this: unknown): string {
  const view = exception_view(this);
  return view === undefined ? exception_message(this) : view.message;
}
export function exceptionStack(this: unknown) {
  const view = exception_view(this);
  return view === undefined ? exception_stack(this) : view.stack;
}

export function headersAppend(this: unknown, name: string, value: string) { headers_append(this, textOr(name, "undefined"), textOr(value, "undefined")); }
export function headersSet(this: unknown, name: string, value: string) { headers_set(this, textOr(name, "undefined"), textOr(value, "undefined")); }
export function headersDelete(this: unknown, name: string) { headers_delete(this, textOr(name, "undefined")); }
export function headersGet(this: unknown, name: string) { return headers_get(this, textOr(name, "undefined")); }
export function headersHas(this: unknown, name: string) { return headers_has(this, textOr(name, "undefined")); }

export function responseStatus(this: unknown) { return response_status(this); }
export function responseStatusText(this: unknown) { return response_status_text(this); }
export function responseOk(this: unknown) { return response_ok(this); }
export function responseHeaders(this: unknown) { return response_headers(this); }
export function responseBody(this: unknown) { return response_body(this); }
export function responseBodyUsed(this: unknown) { return response_body_used(this); }
export function responseBytes(this: unknown) { return response_bytes(this); }
export function responseText(this: unknown) { return response_text(this); }
export function responseJson(this: unknown) { return response_json(this); }

export function requestVerb(this: unknown) { return request_method(this); }
export function requestUrl(this: unknown) { return request_url(this); }
export function requestHeaders(this: unknown) { return request_headers(this); }
export function requestBody(this: unknown) { return request_body(this); }
export function requestBodyUsed(this: unknown) { return request_body_used(this); }
export function requestBytes(this: unknown) { return request_bytes(this); }
export function requestText(this: unknown) { return request_text(this); }
export function requestJson(this: unknown) { return request_json(this); }

export function writableLocked(this: unknown) { return writable_locked(this); }
export function writableGetWriter(this: unknown) { return writable_get_writer(this); }
export function writerWrite<T>(this: unknown, chunk: T) { return writer_write(this, typeof chunk === "string" ? text_encode(chunk) : chunk); }
export function writerClose(this: unknown) { return writer_close(this); }
export function writerReleaseLock(this: unknown) { writer_release_lock(this); }

export function readableLocked(this: unknown) { return readable_locked(this); }
export function readableGetReader<O>(this: unknown, options: O) {
  return options === undefined || options === null
    ? readable_get_reader(this)
    : readerWithOptions(this, options);
}
function readerWithOptions<S, O>(stream: S, options: O) {
  if (!isObject(options)) {
    throw new TypeError("Failed to execute 'getReader' on 'ReadableStream': parameter 1 is not of type 'object'");
  }
  const { mode } = options;
  return readerForMode(stream, mode);
}
function readerForMode<S, M>(stream: S, mode: M) {
  if (mode === undefined) { return readable_get_reader(stream); }
  if (mode !== "byob") { throw new TypeError("Invalid reader mode"); }
  return readable_get_byob_reader(stream);
}
export function readableValues(this: unknown) {
  const reader = readable_get_reader(this);
  let closed = false;
  function release() {
    closed = true;
    reader_release_lock(reader);
  }
  return {
    [Symbol.asyncIterator]() { return this; },
    async next() {
      if (closed) return { done: true, value: undefined };
      try {
        const result = await reader_read(reader);
        const done = read_done(result);
        if (done) release();
        return { done, value: read_value(result) };
      } catch (error) {
        release();
        throw error;
      }
    },
    async return(value: any) {
      if (!closed) {
        try { await reader_cancel(reader); }
        finally { release(); }
      }
      return { done: true, value };
    },
  };
}

export function readableCancel(this: unknown) { return readable_cancel(this); }
export function readerRead(this: unknown) { return reader_read(this); }
export function readerReadByob<O>(this: unknown, view: Uint8Array, options: O) { return reader_read_byob(this, view, numberOr(options?.min, 1)); }
export function readerCancel(this: unknown) { return reader_cancel(this); }
export function readerReleaseLock(this: unknown) { reader_release_lock(this); }

export function readDone(this: unknown) { return read_done(this); }
export function readValue(this: unknown) { return read_value(this); }
