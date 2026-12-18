//! Statically checked forward and anchored-reverse DFA execution with optional NFA captures.
use crate::runtime;
use perry_rt_sys::layout::regex::{
    CAPTURE_PROGRAM, DFA_CLASSES, DFA_ROWS, GLOBAL, GROUP_COUNT, LookCode, MAX_CAPTURES,
    MAX_PENDING, MAX_STATES, MAX_THREADS, NAMES_OFFSET, NfaState, NfaTable, PROGRAM_HEADER,
    REVERSE_OFFSET, Regex,
};

#[cfg_attr(target_arch = "wasm32", link(wasm_import_module = "__perry_helper"))]
unsafe extern "C" {
    fn std_regex_properties(array: *mut u8, index: f64, input: *mut u8, groups: *mut u8);
    fn std_json_object() -> *mut u8;
    fn std_json_set(object: *mut u8, key: *mut u8, value: *mut u8);
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_regex_clone(regex: &Regex) -> *mut Regex {
    let object = runtime::object!(Regex; program, source, flags);
    unsafe {
        object.write(Regex {
            last_index: 0.0,
            ..*regex
        });
    }
    object
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_regex_source(regex: &Regex) -> *mut u8 {
    regex.source
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_regex_flags(regex: &Regex) -> *mut u8 {
    regex.flags
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_regex_last_index(regex: &Regex) -> f64 {
    regex.last_index
}
#[unsafe(no_mangle)]
pub(crate) extern "C" fn std_regex_set_last_index(regex: &mut Regex, value: f64) {
    regex.last_index = value;
}

#[inline(always)]
unsafe fn read_u16(ptr: *const u8) -> u16 {
    unsafe { ptr.cast::<u16>().read_unaligned() }
}

#[inline(always)]
unsafe fn read_u32(ptr: *const u8) -> u32 {
    unsafe { ptr.cast::<u32>().read_unaligned() }
}

#[inline(always)]
fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn look_matches(code: LookCode, text: &[u8], cursor: usize) -> bool {
    let prev_word = cursor > 0 && text.get(cursor - 1).is_some_and(|&b| is_word_byte(b));
    let curr_word = text.get(cursor).is_some_and(|&b| is_word_byte(b));
    match code {
        LookCode::Start => cursor == 0,
        LookCode::End => cursor == text.len(),
        LookCode::StartLine => cursor == 0 || text.get(cursor - 1) == Some(&b'\n'),
        LookCode::EndLine => cursor == text.len() || text.get(cursor) == Some(&b'\n'),
        LookCode::WordBoundary => prev_word != curr_word,
        LookCode::NotWordBoundary => prev_word == curr_word,
        LookCode::WordStart => !prev_word && curr_word,
        LookCode::WordEnd => prev_word && !curr_word,
    }
}

#[derive(Clone, Copy, Default)]
struct Slots {
    bounds: [[u32; 2]; MAX_CAPTURES],
    present: u8,
}

#[derive(Clone, Copy)]
enum Pending {
    Visit(u16),
    Restore {
        slot: u8,
        previous: u32,
        present: u8,
    },
    RestoreMask(u8),
}

/// # Safety
/// `program` must be a compiler-generated regex table.
unsafe fn group_count(program: *const u8) -> usize {
    usize::from(unsafe { read_u16(program.add(GROUP_COUNT)) })
}

struct Threads<'a> {
    entries: [(&'a [[u8; 4]], Slots); MAX_THREADS],
    len: usize,
}

impl Default for Threads<'_> {
    fn default() -> Self {
        Self {
            entries: [(&[], Slots::default()); MAX_THREADS],
            len: 0,
        }
    }
}

struct Nfa<'a> {
    table: NfaTable<'a>,
    text: &'a [u8],
    end: usize,
    slots: Slots,
    matched: Slots,
    visited: [u64; MAX_STATES / 64],
}

impl<'a> Nfa<'a> {
    fn closure(&mut self, cursor: usize, seed: u16, next: &mut Threads<'a>) -> bool {
        use Pending::*;
        let mut stack = [Visit(seed); MAX_PENDING];
        let mut len = 1;
        while len > 0 {
            len -= 1;
            let state = match stack[len] {
                Visit(state) => state,
                Restore {
                    slot,
                    previous,
                    present,
                } => {
                    self.slots.bounds[usize::from(slot / 2)][usize::from(slot % 2)] = previous;
                    self.slots.present = present;
                    continue;
                }
                RestoreMask(mask) => {
                    self.slots.present = mask;
                    continue;
                }
            };
            let word = (state >> 6) as usize;
            let bit = 1u64 << (state & 63);
            if self.visited[word] & bit != 0 {
                continue;
            }
            self.visited[word] |= bit;
            match self.table.state(state) {
                NfaState::Ranges(ranges) => {
                    next.entries[next.len] = (ranges, self.slots);
                    next.len += 1;
                }
                NfaState::Look(code, target) => {
                    if look_matches(code, self.text, cursor) {
                        stack[len] = Visit(target);
                        len += 1;
                    }
                }
                NfaState::Union(alternates) => {
                    for &target in alternates.iter().rev() {
                        stack[len] = Visit(u16::from_le_bytes(target));
                        len += 1;
                    }
                }
                NfaState::Capture(slot, target) => {
                    // The DFA supplies the whole match.
                    if let Some(slot) = slot.checked_sub(2) {
                        let group = slot / 2;
                        let bound =
                            &mut self.slots.bounds[usize::from(group)][usize::from(slot % 2)];
                        let previous = core::mem::replace(bound, cursor as u32);
                        stack[len] = Restore {
                            slot,
                            previous,
                            present: self.slots.present,
                        };
                        len += 1;
                        if slot % 2 == 1 {
                            self.slots.present |= 1 << group;
                        }
                    }
                    stack[len] = Visit(target);
                    len += 1;
                }
                NfaState::Reset(mask, target) => {
                    if self.slots.present & mask != 0 {
                        stack[len] = RestoreMask(self.slots.present);
                        len += 1;
                        self.slots.present &= !mask;
                    }
                    stack[len] = Visit(target);
                    len += 1;
                }
                NfaState::Match if cursor == self.end => {
                    self.matched = self.slots;
                    return true;
                }
                NfaState::Fail | NfaState::Match => {}
            }
        }
        false
    }
}

unsafe fn extract_captures(program: *const u8, text: &[u8], start: usize, end: usize) -> Slots {
    let nfa_offset = unsafe { read_u32(program.add(CAPTURE_PROGRAM)) } as usize;
    assert!(nfa_offset != 0, "missing regex capture program");
    let bytes = unsafe {
        let end = read_u32(program.add(NAMES_OFFSET)) as usize;
        core::slice::from_raw_parts(program.add(nfa_offset), end - nfa_offset)
    };
    let mut nfa = Nfa {
        table: NfaTable::read(bytes),
        text,
        end,
        slots: Slots::default(),
        matched: Slots::default(),
        visited: [0; MAX_STATES / 64],
    };
    let mut current = Threads::default();
    let mut next = Threads::default();
    nfa.closure(start, nfa.table.start(), &mut current);
    for (cursor, &byte) in text.iter().enumerate().take(end).skip(start) {
        if current.len == 0 {
            break;
        }
        next.len = 0;
        nfa.visited.fill(0);
        for &(ranges, slots) in &current.entries[..current.len] {
            let target = ranges.iter().find(|r| r[0] <= byte && byte <= r[1]);
            if let Some(&[_, _, lo, hi]) = target {
                nfa.slots = slots;
                if nfa.closure(cursor + 1, u16::from_le_bytes([lo, hi]), &mut next) {
                    break;
                }
            }
        }
        core::mem::swap(&mut current, &mut next);
    }
    nfa.matched
}

/// # Safety
/// `program` must be a compiler-generated regex table.
unsafe fn is_global(program: *const u8) -> bool {
    unsafe { *program.add(GLOBAL) != 0 }
}

/// One direction of a compiled table: rows are `[flags: u16, next row offset per class: u16...]`.
#[derive(Clone, Copy)]
struct Dfa {
    base: *const u8,
    classes: *const u8,
    end_column: usize,
}

impl Dfa {
    /// # Safety
    /// `base` heads a compiler-generated DFA with a static byte-class map and state rows.
    unsafe fn new(base: *const u8) -> Self {
        unsafe {
            Self {
                base,
                classes: read_u32(base.add(DFA_CLASSES)) as *const u8,
                end_column: usize::from(read_u16(base)),
            }
        }
    }

    /// # Safety
    /// `state` is a row of this table.
    unsafe fn step(self, state: *const u8, byte: u8) -> *const u8 {
        let class = unsafe { *self.classes.add(usize::from(byte)) };
        unsafe { self.goto(state, 2 + usize::from(class) * 2) }
    }

    /// # Safety
    /// `column` of `state` holds a row offset of this table.
    unsafe fn goto(self, state: *const u8, column: usize) -> *const u8 {
        unsafe {
            self.base
                .add(DFA_ROWS + usize::from(read_u16(state.add(column))))
        }
    }

    /// DFA matches lag by one byte. The final transition consults the byte outside
    /// the search range, or end-of-input when the range reaches the edge of the text.
    unsafe fn find<const REVERSE: bool>(
        self,
        text: &[u8],
        start: usize,
        end: usize,
    ) -> Option<usize> {
        let (mut at, limit, adjacent) = if REVERSE {
            (end, start, text.get(end))
        } else {
            (start, end, start.checked_sub(1).and_then(|i| text.get(i)))
        };
        let column = match adjacent {
            None => 2,
            Some(&b) if is_word_byte(b) => 4,
            Some(_) => 6,
        };
        let mut state = unsafe { self.goto(self.base, column) };
        let mut found = None;
        loop {
            let byte = if REVERSE {
                at.checked_sub(1).and_then(|i| text.get(i))
            } else {
                text.get(at)
            };
            state = unsafe {
                match byte {
                    Some(&b) => self.step(state, b),
                    None => self.goto(state, self.end_column),
                }
            };
            let flags = unsafe { read_u16(state) };
            if flags & 1 != 0 {
                found = Some(at);
            }
            if at == limit || flags & 2 != 0 {
                return found;
            }
            if REVERSE {
                at -= 1;
            } else {
                at += 1;
            }
        }
    }
}

unsafe fn next_match(text: &[u8], mut pos: usize, program: *const u8) -> Option<(usize, usize)> {
    let forward = unsafe { Dfa::new(program.add(PROGRAM_HEADER)) };
    while pos <= text.len() {
        let end = unsafe { forward.find::<false>(text, pos, text.len()) }?;
        // Only empty matches can split a UTF-8 scalar. Resume at the next boundary.
        if text
            .get(end)
            .is_some_and(|b| perry_rt_sys::utf8::is_continuation(*b))
        {
            pos = crate::text::pattern::next_boundary(text, end);
            continue;
        }
        let reverse = unsafe { read_u32(program.add(REVERSE_OFFSET)) } as i32;
        let start = if reverse < 0 {
            end - (!reverse) as usize
        } else if end == pos {
            pos
        } else {
            let reverse = unsafe { Dfa::new(program.add(reverse as usize)) };
            unsafe { reverse.find::<true>(text, pos, end) }?
        };
        return Some((start, end));
    }
    None
}

unsafe fn matches(text: &[u8], program: *const u8) -> impl Iterator<Item = (usize, usize)> {
    crate::text::pattern::matches(text, move |from| unsafe { next_match(text, from, program) })
}

#[derive(Default)]
enum Captures {
    #[default]
    None,
    Whole {
        count: usize,
        range: core::ops::Range<usize>,
    },
    Groups {
        count: usize,
        slots: Slots,
    },
}

impl Captures {
    unsafe fn for_match(program: *const u8, text: &[u8], start: usize, end: usize) -> Self {
        let count = unsafe { group_count(program) } - 1;
        if count == 0 {
            Self::None
        } else if unsafe { read_u32(program.add(CAPTURE_PROGRAM)) } == 0 {
            Self::Whole {
                count,
                range: start..end,
            }
        } else {
            Self::Groups {
                count,
                slots: unsafe { extract_captures(program, text, start, end) },
            }
        }
    }

    fn count(&self) -> usize {
        match self {
            Self::None => 0,
            Self::Whole { count, .. } | Self::Groups { count, .. } => *count,
        }
    }

    fn range(&self, group: usize) -> Option<core::ops::Range<usize>> {
        match self {
            Self::None => None,
            Self::Whole { range, .. } => Some(range.clone()),
            Self::Groups { slots, .. } => {
                let index = group - 1;
                let &[start, end] = slots.bounds.get(index)?;
                (slots.present & (1 << index) != 0).then_some(start as usize..end as usize)
            }
        }
    }
}

pub(crate) fn push_substitution(
    out: &mut runtime::Buffer,
    text: &[u8],
    start: usize,
    end: usize,
    replacement: &[u8],
) {
    substitute(
        out,
        text,
        start,
        end,
        replacement,
        &Captures::default(),
        None,
    );
}

#[derive(Clone, Copy)]
struct Names(*const u8);

impl Iterator for Names {
    type Item = (usize, &'static [u8]);

    fn next(&mut self) -> Option<Self::Item> {
        // Names only comes from an immutable compiler table, terminated by group zero.
        unsafe {
            let group = read_u16(self.0) as usize;
            if group == 0 {
                return None;
            }
            let len = read_u16(self.0.add(2)) as usize;
            let name = core::slice::from_raw_parts(self.0.add(4), len);
            self.0 = self.0.add(4 + len);
            Some((group, name))
        }
    }
}

unsafe fn names(program: *const u8) -> Option<Names> {
    let table = unsafe { program.add(read_u32(program.add(NAMES_OFFSET)) as usize) };
    (unsafe { read_u16(table) } != 0).then_some(Names(table))
}

fn substitute(
    out: &mut runtime::Buffer,
    text: &[u8],
    start: usize,
    end: usize,
    replacement: &[u8],
    captures: &Captures,
    names: Option<Names>,
) {
    if !replacement.contains(&b'$') {
        out.extend_from_slice(replacement);
        return;
    }
    let group_count = captures.count();
    let mut index = 0;
    while let Some(&ch) = replacement.get(index) {
        if ch == b'$'
            && let Some(&next) = replacement.get(index + 1)
        {
            match next {
                b'$' => {
                    out.push(b'$');
                    index += 2;
                }
                b'&' => {
                    out.extend_from_slice(&text[start..end]);
                    index += 2;
                }
                b'`' => {
                    out.extend_from_slice(&text[..start]);
                    index += 2;
                }
                b'\'' => {
                    out.extend_from_slice(&text[end..]);
                    index += 2;
                }
                b'<' if let Some(mut names) = names
                    && let Some(close) =
                        replacement[index + 2..].iter().position(|&b| b == b'>') =>
                {
                    let name = &replacement[index + 2..index + 2 + close];
                    if let Some((group, _)) = names.find(|(_, candidate)| *candidate == name)
                        && let Some(range) = captures.range(group)
                    {
                        out.extend_from_slice(&text[range]);
                    }
                    index += close + 3;
                }
                b'0'..=b'9' if group_count > 0 => {
                    let d1 = (next - b'0') as usize;
                    if let Some(&d2_ch @ b'0'..=b'9') = replacement.get(index + 2) {
                        let two = d1 * 10 + (d2_ch - b'0') as usize;
                        if two >= 1 && two <= group_count {
                            if let Some(range) = captures.range(two) {
                                out.extend_from_slice(&text[range]);
                            }
                            index += 3;
                            continue;
                        }
                    }
                    if d1 >= 1 && d1 <= group_count {
                        if let Some(range) = captures.range(d1) {
                            out.extend_from_slice(&text[range]);
                        }
                        index += 2;
                    } else {
                        out.push(b'$');
                        index += 1;
                    }
                }
                _ => {
                    out.push(b'$');
                    index += 1;
                }
            }
        } else {
            out.push(ch);
            index += 1;
        }
    }
}

/// # Safety
/// `text` is a live immutable string, and `regex` holds a compiler-generated DFA table.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_search(text: *mut u8, regex: &Regex) -> f64 {
    let program = regex.program;
    let view = crate::text::view(text);
    unsafe { next_match(view.text.as_bytes(), 0, program) }
        .map_or(-1.0, |(start, _)| f64::from(view.position(start)))
}

/// `s.replace(regex, replacement)` and `s.replaceAll(regex, replacement)`.
///
/// # Safety
/// `string` and `replacement` are live immutable strings, and `regex` holds a DFA table.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_replace(
    string: *mut u8,
    regex: &mut Regex,
    replacement: *mut u8,
) -> *mut u8 {
    let program = regex.program;
    let global = unsafe { is_global(program) };
    if global {
        regex.last_index = 0.0;
    }
    let view = crate::text::view(string);
    let text = view.text.as_bytes();
    let rep = unsafe { runtime::bytes(replacement) };
    let names = unsafe { names(program) };
    view.replace(
        unsafe { matches(text, program) },
        global,
        |out, start, end| {
            let captures = if rep.contains(&b'$') {
                unsafe { Captures::for_match(program, text, start, end) }
            } else {
                Captures::default()
            };
            substitute(out, text, start, end, rep, &captures, names);
        },
    )
}

unsafe fn capture_values(
    view: &crate::text::View,
    program: *const u8,
    start: usize,
    end: usize,
) -> impl Iterator<Item = *mut u8> {
    let captures = unsafe { Captures::for_match(program, view.text.as_bytes(), start, end) };
    (1..=captures.count()).map(move |group| {
        captures
            .range(group)
            .map_or(core::ptr::null_mut(), |range| {
                view.piece(range.start, range.end)
            })
    })
}

/// `regex.exec(s)`.
///
/// # Safety
/// `string` is a live immutable string, and `regex` holds a DFA table.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_exec(string: *mut u8, regex: &mut Regex) -> *mut u8 {
    let view = crate::text::view(string);
    let Some((start, end)) = (unsafe { exec_range(&view, regex) }) else {
        return core::ptr::null_mut();
    };
    unsafe { match_array(&view, regex.program, start, end, string) }
}

unsafe fn exec_range(view: &crate::text::View, regex: &mut Regex) -> Option<(usize, usize)> {
    let global = unsafe { is_global(regex.program) };
    let from = if global { regex.last_index as u64 } else { 0 };
    let found = unsafe { find_from(view, regex.program, from) };
    if global {
        regex.last_index = found.map_or(0.0, |(_, end)| f64::from(view.position(end)));
    }
    found
}

/// The next match at or after scalar position `from`; none past the end of the text.
unsafe fn find_from(
    view: &crate::text::View,
    program: *const u8,
    from: u64,
) -> Option<(usize, usize)> {
    if from > view.scalars {
        return None;
    }
    unsafe { next_match(view.text.as_bytes(), view.offset(from), program) }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_test(string: *mut u8, regex: &mut Regex) -> bool {
    unsafe { exec_range(&crate::text::view(string), regex).is_some() }
}

/// # Safety
/// `string` is live, `regex` holds a compiler table, and `from` is a scalar position.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_exec_from(
    string: *mut u8,
    regex: &Regex,
    from: f64,
) -> *mut u8 {
    let view = crate::text::view(string);
    let Some((start, end)) = (unsafe { find_from(&view, regex.program, from as u64) }) else {
        return core::ptr::null_mut();
    };
    unsafe { match_array(&view, regex.program, start, end, string) }
}

unsafe fn match_array(
    view: &crate::text::View,
    program: *const u8,
    start: usize,
    end: usize,
    string: *mut u8,
) -> *mut u8 {
    let group_count = unsafe { group_count(program) };
    let mut result = runtime::ReferenceArray::with_capacity(group_count as u32);
    result.push(view.piece(start, end));
    let mut names = unsafe { names(program) }.into_iter().flatten().peekable();
    let groups = if names.peek().is_some() {
        unsafe { std_json_object() }
    } else {
        core::ptr::null_mut()
    };
    for (index, capture) in unsafe { capture_values(view, program, start, end) }.enumerate() {
        result.push(capture);
        if let Some((_, bytes)) = names.next_if(|&(slot, _)| slot == index + 1) {
            let key = unsafe { runtime::adopt(bytes.as_ptr() as *mut u8, bytes.len() as u32) };
            unsafe { std_json_set(groups, key, capture) };
        }
    }
    let array = result.finish();
    unsafe { std_regex_properties(array, f64::from(view.position(start)), string, groups) };
    array
}

/// `s.match(regex)`.
///
/// # Safety
/// `string` is a live immutable string, and `regex` holds a DFA table.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_match(string: *mut u8, regex: &mut Regex) -> *mut u8 {
    unsafe {
        if is_global(regex.program) {
            std_regex_match_global(string, regex)
        } else {
            std_regex_exec(string, regex)
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_match_global(
    string: *mut u8,
    regex: &mut Regex,
) -> *mut u8 {
    let program = regex.program;
    regex.last_index = 0.0;
    let view = crate::text::view(string);
    let mut ranges = unsafe { matches(view.text.as_bytes(), program) }.peekable();
    if ranges.peek().is_none() {
        return core::ptr::null_mut();
    }
    runtime::array(ranges.map(|(start, end)| view.piece(start, end)))
}

/// `s.split(regex)`.
///
/// # Safety
/// `string` is a live immutable string, and `regex` holds a DFA table.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_regex_split(string: *mut u8, regex: &Regex) -> *mut u8 {
    let program = regex.program;
    let view = crate::text::view(string);
    let ranges = unsafe { matches(view.text.as_bytes(), program) };
    view.split(ranges, 0, |start, end| unsafe {
        capture_values(&view, program, start, end)
    })
}
