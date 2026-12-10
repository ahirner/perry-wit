//! Bodies, and constructed `Response` and `Request` objects.
use crate::{
    headers::set_default,
    readable::{Form, Readable, drain, settle_body, snapshot_stream, take_parsed},
    *,
};

/// The body both `Response` and `Request` start with: a snapshot taken at construction, or a
/// stream (fetched responses). `body` creates the snapshot's stream on first access.
#[repr(C)]
pub(crate) struct Body {
    /// 1 once read.
    used: u32,
    /// The snapshot, or null without one.
    pub(crate) data: *mut u8,
    len: u32,
    /// The body's stream, once created.
    pub(crate) stream: *mut Readable,
}

impl Body {
    fn snapshot(view: *mut u8) -> Body {
        if view.is_null() {
            return Body::none();
        }
        // SAFETY: compiled code passes a `Uint8Array`.
        let source = unsafe { view_bytes(view) };
        let mut copy = Buffer::new();
        copy.extend_from_slice(source);
        let data = copy.as_slice().as_ptr() as *mut u8;
        Body {
            used: 0,
            data: if source.is_empty() { alloc(0) } else { data },
            len: source.len() as u32,
            stream: core::ptr::null_mut(),
        }
    }

    pub(crate) fn none() -> Body {
        Body {
            used: 0,
            data: core::ptr::null_mut(),
            len: 0,
            stream: core::ptr::null_mut(),
        }
    }

    /// A body read from `stream`.
    pub(crate) fn streamed(stream: *mut Readable) -> Body {
        Body {
            stream,
            ..Body::none()
        }
    }
}

fn body<'a>(object: *mut u8) -> &'a mut Body {
    // SAFETY: responses and requests start with their body.
    unsafe { &mut *(object as *mut Body) }
}

/// `bodyUsed` of a response or request.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_body_used(object: *mut u8) -> u32 {
    let body = body(object);
    // SAFETY: bodies keep their streams.
    body.used | u32::from(!body.stream.is_null() && unsafe { (*body.stream).disturbed } != 0)
}

/// `body` of a response or request: its stream, or null without a body.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_body_stream(object: *mut u8) -> *mut u8 {
    let body = body(object);
    if body.stream.is_null() && !body.data.is_null() && body.used == 0 {
        body.stream = snapshot_stream(body.data, body.len);
    }
    body.stream as *mut u8
}

/// Take the body for reading: its bytes, or a rejected promise if it was read already.
fn consume(object: *mut u8, promise: *mut u8) -> Option<&'static [u8]> {
    let body = body(object);
    if body.used != 0 {
        perry_rt_sys::reject_static!(
            promise,
            TYPE_ERROR,
            "Body is unusable: Body has already been read"
        );
        return None;
    }
    if body.data.is_null() {
        return Some(&[]);
    }
    body.used = 1;
    // SAFETY: the snapshot lives in the task region.
    Some(unsafe { slice(body.data as u32, body.len) })
}

/// Read the whole body as `form`, consuming its snapshot on first read. A snapshot settles
/// through `settle`, which each consumer instantiates, so only `json()` reaches the parser.
fn read(object: *mut u8, form: Form, settle: impl FnOnce(*mut u8, &[u8])) -> *mut u8 {
    let promise = promise_new();
    if !body(object).stream.is_null() {
        drain(body(object).stream, form, promise);
    } else if let Some(contents) = consume(object, promise) {
        settle(promise, contents);
    }
    promise
}

/// `await body.bytes()`: a `Uint8Array` of the body.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_body_bytes(object: *mut u8) -> *mut u8 {
    read(object, Form::Bytes, |promise, contents| {
        settle_body(promise, Form::Bytes, contents)
    })
}

/// `await body.text()`: the body decoded as UTF-8 (BOM removed, invalid bytes replaced).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_body_text(object: *mut u8) -> *mut u8 {
    read(object, Form::Text, |promise, contents| {
        settle_body(promise, Form::Text, contents)
    })
}

/// `await body.json()`: the body's text parsed as JSON (`SyntaxError` if it is not).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_body_json(object: *mut u8) -> *mut u8 {
    let promise = read(object, Form::Json, settle_json);
    web_json_settle();
    promise
}

/// Parse the `json()` bodies read to completion since the last call. Compiled code calls
/// this after each event when the program uses `json()`, while stream readers queue completed bodies.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_json_settle() {
    take_parsed(settle_json);
}

fn settle_json(promise: *mut u8, contents: &[u8]) {
    let string = perry_rt_sys::from_utf8_lossy(contents, true);
    // SAFETY: `from_utf8_lossy` returns a live string with immutable UTF-8 bytes.
    let parsed = unsafe { helper::json_parse_text(string) };
    if parsed >> 32 == 0 {
        resolve(promise, parsed);
    } else {
        reject_with(
            promise,
            perry_rt_sys::SYNTAX_ERROR,
            // SAFETY: as above.
            perry_rt_sys::json_syntax_message(unsafe { bytes(string) }, parsed as u32),
        );
    }
}

// --- Response -----------------------------------------------------------------------------

#[repr(C)]
pub(crate) struct Response {
    pub(crate) body: Body,
    pub(crate) status: f64,
    pub(crate) status_text: *mut u8,
    pub(crate) headers: *mut u8,
}

fn response<'a>(r: *mut u8) -> &'a Response {
    // SAFETY: compiled code passes responses.
    unsafe { &*(r as *const Response) }
}

/// Construct `new Response(body, { status, statusText, headers })`, where `text` marks a string body.
///
/// # Safety
/// `view` must be null or a `Uint8Array`, `status_text` a string, and `h` a header list.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn web_response_new(
    view: *mut u8,
    text: u32,
    status: f64,
    status_text: *mut u8,
    h: *mut u8,
) -> *mut u8 {
    new_response(!view.is_null(), text != 0, status, status_text, h, || {
        Body::snapshot(view)
    })
}

/// Construct a response over the original readable stream.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_response_new_stream(
    stream: *mut Readable,
    status: f64,
    status_text: *mut u8,
    headers: *mut u8,
) -> *mut u8 {
    // SAFETY: the Readable operand is a live stream.
    let source = unsafe { &*stream };
    if source.locked != 0 || source.disturbed != 0 {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Invalid state: ReadableStream is locked or disturbed"
        );
        return core::ptr::null_mut();
    }
    new_response(true, false, status, status_text, headers, || {
        Body::streamed(stream)
    })
}

fn new_response(
    has_body: bool,
    text: bool,
    status: f64,
    status_text: *mut u8,
    h: *mut u8,
    body: impl FnOnce() -> Body,
) -> *mut u8 {
    if !(200.0..=599.0).contains(&status) || status != (status as u32) as f64 {
        perry_rt_sys::raise_static!(
            RANGE_ERROR,
            "init[\"status\"] must be in the range of 200 to 599, inclusive."
        );
        return core::ptr::null_mut();
    }
    // SAFETY: compiled code passes a string.
    let reason = unsafe { bytes(status_text) };
    // SAFETY: helper call on an input string.
    if unsafe { helper::fetch_status_text(reason.as_ptr(), reason.len() as u32) } == INVALID {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid statusText");
        return core::ptr::null_mut();
    }
    if has_body && matches!(status as u32, 204 | 205 | 304) {
        perry_rt_sys::raise_static!(
            TYPE_ERROR,
            "Response constructor: Invalid response status code"
        );
        return core::ptr::null_mut();
    }
    if text {
        set_default(h, b"content-type", b"text/plain;charset=UTF-8");
    }
    let r = perry_rt_sys::object!(Response; body.data, body.stream, status_text, headers);
    // SAFETY: a fresh block.
    unsafe {
        r.write(Response {
            body: body(),
            status,
            status_text,
            headers: h,
        })
    };
    r as *mut u8
}

crate::web_getters! {
    web_response_status(r: *mut u8) -> f64 => response(r).status;
    web_response_status_text(r: *mut u8) -> *mut u8 => response(r).status_text;
    web_response_ok(r: *mut u8) -> u32 => u32::from((200.0..300.0).contains(&response(r).status));
    web_response_headers(r: *mut u8) -> *mut u8 => response(r).headers;
}

// --- Request ------------------------------------------------------------------------------

#[repr(C)]
struct Request {
    body: Body,
    url: *mut u8,
    method: *mut u8,
    headers: *mut u8,
}

fn request<'a>(r: *mut u8) -> &'a Request {
    // SAFETY: compiled code passes requests.
    unsafe { &*(r as *const Request) }
}

/// Normalized methods indexed by the tag returned by `perry-fetch`.
const METHODS: [perry_rt_sys::StaticText; 7] = [
    perry_rt_sys::StaticText::new("GET"),
    perry_rt_sys::StaticText::new("HEAD"),
    perry_rt_sys::StaticText::new("POST"),
    perry_rt_sys::StaticText::new("PUT"),
    perry_rt_sys::StaticText::new("DELETE"),
    perry_rt_sys::StaticText::new(""),
    perry_rt_sys::StaticText::new("OPTIONS"),
];

/// Construct `new Request(url, { method, headers, body })`, where `text` marks a string body.
///
/// # Safety
/// `url` and `method` must be strings, `view` null or a `Uint8Array`, and `h` a header list.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn web_request_new(
    url: *mut u8,
    method: *mut u8,
    view: *mut u8,
    text: u32,
    h: *mut u8,
) -> *mut u8 {
    let (output, tag) =
        match unsafe { validate_request_init(url, method, !view.is_null(), text, h) } {
            Ok(ok) => ok,
            Err(msg) => {
                perry_rt_sys::raise_string(TYPE_ERROR, msg);
                return core::ptr::null_mut();
            }
        };
    // SAFETY: the helper wrote six little-endian lengths, then the URL at 32.
    let normalized = unsafe { from_bytes(slice(output as u32 + 32, word(output, 20))) };
    let method = match METHODS.get(tag as usize) {
        Some(name) if !name.as_str().is_empty() => from_static(*name),
        _ => method,
    };
    let r = perry_rt_sys::object!(Request; body.data, body.stream, url, method, headers);
    // SAFETY: a fresh block.
    unsafe {
        r.write(Request {
            body: Body::snapshot(view),
            url: normalized,
            method,
            headers: h,
        })
    };
    r as *mut u8
}

crate::web_getters! {
    web_request_method(r: *mut u8) -> *mut u8 => request(r).method;
    web_request_url(r: *mut u8) -> *mut u8 => request(r).url;
    web_request_headers(r: *mut u8) -> *mut u8 => request(r).headers;
}
