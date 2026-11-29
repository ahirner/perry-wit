//! The declared HTTP(S) URL subset. A linked search-params value retains its URL owner.
use crate::{Buffer, TYPE_ERROR, alloc, bytes, from_bytes, from_static, helper};
use perry_rt_sys::adopt;

/// The string a `URL` or `URLSearchParams` value owns: a serialized URL, or the bare query of a
/// standalone `URLSearchParams`. `url.searchParams` is its URL's record, so appending through it
/// rewrites the URL.
#[repr(C)]
struct UrlOrQuery {
    serialized: *mut u8,
    bare_query: bool,
}

impl UrlOrQuery {
    fn allocate(serialized: *mut u8, bare_query: bool) -> *mut u8 {
        let record = perry_rt_sys::object!(UrlOrQuery; serialized);
        // SAFETY: a fresh record whose shape traces serialized, its only pointer field.
        unsafe {
            record.write(Self {
                serialized,
                bare_query,
            })
        };
        record.cast()
    }

    /// The text before the query, the query without its `?`, and the fragment.
    fn query_parts(&self) -> (&'static [u8], &'static [u8], &'static [u8]) {
        let serialized = text(self.serialized);
        if self.bare_query {
            return (&[], serialized, &[]);
        }
        let p = parts(serialized);
        (
            &serialized[..p.query],
            serialized.get(p.query + 1..p.hash).unwrap_or_default(),
            &serialized[p.hash..],
        )
    }
}

fn record(value: *mut u8) -> &'static mut UrlOrQuery {
    // SAFETY: generated code passes live URL or URLSearchParams records, without an intervening
    // collection.
    unsafe { &mut *value.cast::<UrlOrQuery>() }
}

fn text(value: *mut u8) -> &'static [u8] {
    // SAFETY: generated code and URL fields hold Perry strings.
    unsafe { bytes(value) }
}

fn view(bytes: &[u8]) -> *mut u8 {
    // SAFETY: slices refer to validated, immutable URL strings or owned UTF-8 buffers.
    unsafe { adopt(bytes.as_ptr().cast_mut(), bytes.len() as u32) }
}

fn normalize(input: &[u8]) -> Option<*mut u8> {
    let capacity = u32::try_from(input.len())
        .ok()?
        .checked_mul(4)?
        .checked_add(64)?;
    let output = alloc(capacity);
    // SAFETY: disjoint, initialized input and writable output; the helper never allocates.
    let length =
        unsafe { helper::fetch_url_value(input.as_ptr(), input.len() as u32, output, capacity) };
    (length != u32::MAX).then(|| unsafe { adopt(output, length) })
}

struct Parts {
    scheme: usize,
    path: usize,
    query: usize,
    hash: usize,
}

fn parts(href: &[u8]) -> Parts {
    let scheme = href.iter().position(|b| *b == b':').unwrap_or(href.len());
    let path = href[scheme + 3..]
        .iter()
        .position(|b| *b == b'/')
        .map_or(href.len(), |p| scheme + 3 + p);
    let hash = href.iter().position(|b| *b == b'#').unwrap_or(href.len());
    let query = href[..hash].iter().position(|b| *b == b'?').unwrap_or(hash);
    Parts {
        scheme,
        path,
        query,
        hash,
    }
}

fn resolve(input: &[u8], base: &[u8]) -> Option<*mut u8> {
    let base = normalize(base)?;
    let base = text(base);
    let p = parts(base);
    let input = input.trim_ascii();
    let colon = input.iter().position(|b| *b == b':');
    let delimiter = input
        .iter()
        .position(|b| b"/\\?#".contains(b))
        .unwrap_or(input.len());
    if colon.is_some_and(|at| at < delimiter) {
        return normalize(input);
    }
    let prefix = if input.starts_with(b"//") || input.starts_with(b"\\\\") {
        p.scheme + 1
    } else if input.starts_with(b"/") || input.starts_with(b"\\") {
        p.path
    } else if input.starts_with(b"?") {
        p.query
    } else if input.is_empty() || input.starts_with(b"#") {
        p.hash
    } else {
        base[..p.query].iter().rposition(|b| *b == b'/')? + 1
    };
    let mut joined = Buffer::new();
    joined.extend_from_slice(&base[..prefix]);
    if input.starts_with(b"\\\\") {
        joined.extend_from_slice(b"//");
        joined.extend_from_slice(&input[2..]);
    } else {
        joined.extend_from_slice(input);
    }
    normalize(joined.as_slice())
}

/// Construct a URL with an optional base string (null means no base).
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_url_new(input: *mut u8, base: *mut u8) -> *mut u8 {
    let href = if base.is_null() {
        normalize(text(input))
    } else {
        resolve(text(input), text(base))
    };
    let Some(href) = href else {
        perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid HTTP(S) URL");
        return core::ptr::null_mut();
    };
    UrlOrQuery::allocate(href, false)
}

/// Read a declared URL field: href, protocol, pathname, username, password, hash,
/// search, host, hostname, port or origin.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_url_get(value: *mut u8, field: f64) -> *mut u8 {
    let href = record(value).serialized;
    if field == 0.0 {
        return href;
    }
    let href = text(href);
    let p = parts(href);
    let authority = &href[p.scheme + 3..p.path];
    let (credentials, host) = authority
        .iter()
        .rposition(|b| *b == b'@')
        .map_or((&b""[..], authority), |at| {
            (&authority[..at], &authority[at + 1..])
        });
    let user_end = credentials
        .iter()
        .position(|b| *b == b':')
        .unwrap_or(credentials.len());
    let port = if host.starts_with(b"[") {
        host.iter().position(|b| *b == b']').map(|at| at + 1)
    } else {
        host.iter().position(|b| *b == b':')
    }
    .unwrap_or(host.len());
    view(match field as u32 {
        1 => &href[..p.scheme + 1],
        2 => &href[p.path..p.query],
        3 => &credentials[..user_end],
        4 => credentials.get(user_end + 1..).unwrap_or_default(),
        5 => {
            if p.hash + 1 < href.len() {
                &href[p.hash..]
            } else {
                b""
            }
        }
        6 => {
            if p.query + 1 < p.hash {
                &href[p.query..p.hash]
            } else {
                b""
            }
        }
        7 => host,
        8 => &host[..port],
        9 => host.get(port + 1..).unwrap_or_default(),
        10 => {
            let mut origin = Buffer::new();
            origin.extend_from_slice(&href[..p.scheme + 3]);
            origin.extend_from_slice(host);
            return view(origin.as_slice());
        }
        _ => return from_static(perry_rt_sys::static_text!("")),
    })
}

/// Replace the pathname, preserving credentials, query and fragment.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_url_set_pathname(value: *mut u8, pathname: *mut u8) {
    let object = record(value);
    let href = text(object.serialized);
    let p = parts(href);
    let path = text(pathname);
    let mut joined = Buffer::new();
    joined.extend_from_slice(&href[..p.path]);
    if !path.starts_with(b"/") && !path.starts_with(b"\\") {
        joined.push(b'/');
    }
    for &byte in path {
        match byte {
            b'?' => joined.extend_from_slice(b"%3F"),
            b'#' => joined.extend_from_slice(b"%23"),
            _ => joined.push(byte),
        }
    }
    joined.extend_from_slice(&href[p.query..]);
    if let Some(href) = normalize(joined.as_slice()) {
        object.serialized = href;
    }
}

fn encode(out: &mut Buffer, input: &[u8], form: bool) {
    for &byte in input {
        if byte.is_ascii_alphanumeric()
            || b"*-._".contains(&byte)
            || (!form && b"!~'()".contains(&byte))
        {
            out.push(byte);
        } else if form && byte == b' ' {
            out.push(b'+');
        } else {
            out.push(b'%');
            out.push(b"0123456789ABCDEF"[(byte >> 4) as usize]);
            out.push(b"0123456789ABCDEF"[(byte & 15) as usize]);
        }
    }
}

/// Form-decode `input` (`+` is a space, valid percent escapes are bytes) and pass the result to
/// `sink` in UTF-8 pieces, replacing ill-formed sequences with U+FFFD as lossy decoding does.
fn decode_form(input: &[u8], mut sink: impl FnMut(&[u8])) {
    let hex = |b: u8| (b as char).to_digit(16).map(|v| v as u8);
    let mut at = 0;
    let mut next = || {
        let byte = *input.get(at)?;
        at += 1;
        if byte == b'%'
            && let Some(pair) = input.get(at..at + 2)
            && let (Some(high), Some(low)) = (hex(pair[0]), hex(pair[1]))
        {
            at += 2;
            return Some(high * 16 + low);
        }
        Some(if byte == b'+' { b' ' } else { byte })
    };
    // Four bytes hold any UTF-8 sequence, so the window judges each one as the whole input would:
    // a valid prefix passes through, and each maximal ill-formed subpart becomes one U+FFFD.
    let mut window = [0; 4];
    let mut filled = 0;
    loop {
        while filled < window.len()
            && let Some(byte) = next()
        {
            window[filled] = byte;
            filled += 1;
        }
        let Some(chunk) = window[..filled].utf8_chunks().next() else {
            return;
        };
        let (piece, used) = match chunk.valid() {
            "" => ("\u{FFFD}", chunk.invalid().len()),
            valid => (valid, valid.len()),
        };
        sink(piece.as_bytes());
        window.copy_within(used..filled, 0);
        filled -= used;
    }
}

/// Whether `input` form-decodes to `name`, compared without allocating.
fn decodes_to(input: &[u8], name: &[u8]) -> bool {
    let mut rest = Some(name);
    decode_form(input, |piece| {
        rest = rest.and_then(|rest| rest.strip_prefix(piece));
    });
    rest.is_some_and(<[u8]>::is_empty)
}

fn decoded(input: &[u8]) -> *mut u8 {
    let mut output = Buffer::new();
    decode_form(input, |piece| output.extend_from_slice(piece));
    // SAFETY: decode_form passes only UTF-8.
    unsafe { output.into_string() }
}

/// Construct a standalone URLSearchParams from a query, dropping one leading `?`.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_params_new(input: *mut u8) -> *mut u8 {
    let query = text(input);
    let serialized = match query.strip_prefix(b"?") {
        Some(rest) => from_bytes(rest),
        None => input,
    };
    UrlOrQuery::allocate(serialized, true)
}

fn pairs(query: &[u8]) -> impl Iterator<Item = (&[u8], &[u8])> {
    query
        .split(|&b| b == b'&')
        .filter(|pair| !pair.is_empty())
        .map(|pair| {
            let end = pair.iter().position(|&b| b == b'=').unwrap_or(pair.len());
            (&pair[..end], pair.get(end + 1..).unwrap_or_default())
        })
}

fn values(owner: &UrlOrQuery, name: *mut u8) -> impl Iterator<Item = *mut u8> {
    let (_, query, _) = owner.query_parts();
    let name = text(name);
    pairs(query)
        .filter(move |(key, _)| decodes_to(key, name))
        .map(|(_, value)| decoded(value))
}

/// The first value named `name`, or null.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_params_get(owner: *mut u8, name: *mut u8) -> *mut u8 {
    values(record(owner), name)
        .next()
        .unwrap_or(core::ptr::null_mut())
}

/// Every value named `name`, in query order.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_params_get_all(owner: *mut u8, name: *mut u8) -> *mut u8 {
    perry_rt_sys::array(values(record(owner), name))
}

/// Append a pair through a standalone or linked URLSearchParams, rewriting its query in form
/// serialization.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_url_append(value: *mut u8, name: *mut u8, item: *mut u8) {
    let owner = record(value);
    let (prefix, query, suffix) = owner.query_parts();
    let mut joined = Buffer::new();
    if !owner.bare_query {
        joined.extend_from_slice(prefix);
        joined.push(b'?');
    }
    for (key, value) in pairs(query) {
        decode_form(key, |piece| encode(&mut joined, piece, true));
        joined.push(b'=');
        decode_form(value, |piece| encode(&mut joined, piece, true));
        joined.push(b'&');
    }
    encode(&mut joined, text(name), true);
    joined.push(b'=');
    encode(&mut joined, text(item), true);
    joined.extend_from_slice(suffix);
    // SAFETY: prefix and suffix are UTF-8 and form serialization produces ASCII.
    owner.serialized = unsafe { joined.into_string() };
}

/// Percent-encode Unicode scalar text with the encodeURIComponent character set.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn web_encode_uri_component(value: *mut u8) -> *mut u8 {
    let mut output = Buffer::new();
    encode(&mut output, text(value), false);
    view(output.as_slice())
}
