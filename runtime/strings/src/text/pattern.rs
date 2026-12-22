//! Non-overlapping match ranges consumed by string and regex methods.
use super::{StringUnit, View, ascii_character, byte_length, invalid_length, width};
use crate::runtime;

pub(crate) fn next_boundary(text: &[u8], pos: usize) -> usize {
    let mut next = pos + 1;
    while text
        .get(next)
        .is_some_and(|b| perry_rt_sys::utf8::is_continuation(*b))
    {
        next += 1;
    }
    next
}

pub(crate) fn matches<'a>(
    text: &'a [u8],
    find: impl Fn(usize) -> Option<(usize, usize)> + Clone + 'a,
) -> impl Iterator<Item = (usize, usize)> + Clone + 'a {
    let mut from = 0;
    core::iter::from_fn(move || {
        if from > text.len() {
            return None;
        }
        let (start, end) = find(from)?;
        from = if start == end {
            next_boundary(text, end)
        } else {
            end
        };
        Some((start, end))
    })
}

impl View {
    pub(crate) fn piece(&self, start: usize, end: usize) -> *mut u8 {
        if start == 0 && end == self.text.len() {
            self.string
        } else if end == start {
            runtime::from_static(perry_rt_sys::static_text!(""))
        } else if end - start == 1 && self.text.as_bytes()[start].is_ascii() {
            ascii_character(self.text.as_bytes()[start])
        } else {
            unsafe { runtime::string_view(self.string, start as u32, end as u32) }
        }
    }

    pub(crate) fn split<C: IntoIterator<Item = *mut u8>>(
        &self,
        mut matches: impl Iterator<Item = (usize, usize)>,
        capacity: u32,
        mut captures: impl FnMut(usize, usize) -> C,
    ) -> *mut u8 {
        if self.text.is_empty() && matches.next().is_some() {
            return runtime::array([]);
        }
        let mut pieces = runtime::ReferenceArray::with_capacity(capacity);
        let mut previous = 0;
        for (start, end) in matches.take_while(|&(start, _)| start < self.text.len()) {
            if end == previous {
                continue;
            }
            pieces.push(self.piece(previous, start));
            for capture in captures(start, end) {
                pieces.push(capture);
            }
            previous = end;
        }
        pieces.push(self.piece(previous, self.text.len()));
        pieces.finish()
    }

    pub(crate) fn replace<'a>(
        &self,
        mut matches: impl Iterator<Item = (usize, usize)> + Clone,
        global: bool,
        replacement: &'a [u8],
        groups: impl Fn(usize, usize) -> crate::regex::Groups,
    ) -> *mut u8 {
        let Some(first) = matches.next() else {
            return self.string;
        };
        let template = replacement.contains(&b'$');
        let text = self.text.as_bytes();
        let count = if global { text.len() as u64 + 1 } else { 1 };

        enum Output<'a> {
            Measure(StringUnit),
            Write(&'a mut runtime::Buffer),
        }
        let render = |mut out: Output| {
            let mut size = 0;
            let mut last: (&[u8], usize) = (&[], 0);
            let mut append = |piece: &'a [u8]| {
                match &mut out {
                    Output::Write(buffer) => buffer.extend_from_slice(piece),
                    Output::Measure(unit) => {
                        if !core::ptr::eq(last.0, piece) {
                            last = (piece, width(*unit, piece));
                        }
                        size = unit.extend(size as usize, 1, last.1)?
                    }
                }
                Some(())
            };
            let mut previous = 0;
            for (start, end) in core::iter::once(first).chain(matches.clone()) {
                if start > previous {
                    append(&text[previous..start])?;
                }
                if template {
                    groups(start, end).substitute(text, start, end, replacement, &mut append)?;
                } else if !replacement.is_empty() {
                    append(replacement)?;
                }
                previous = end;
                if !global {
                    break;
                }
            }
            if previous < text.len() {
                append(&text[previous..])?;
            }
            Some(size)
        };
        // Captures lie in disjoint matches. Only prefix and suffix tokens can copy
        // bytes outside the match, potentially the whole input at every position.
        let copies = if !template {
            count
        } else if replacement.windows(2).any(|s| matches!(s, b"$`" | b"$'")) {
            count.saturating_mul(text.len().max(1) as u64)
        } else {
            count + text.len() as u64
        };
        let mut out = runtime::Buffer::new();
        if StringUnit::Utf16
            .extend(text.len(), copies, replacement.len())
            .is_none()
        {
            let Some(size) = byte_length(self.ascii && replacement.is_ascii(), |unit| {
                render(Output::Measure(unit))
            }) else {
                return invalid_length();
            };
            if size == 0 {
                return self.piece(0, 0);
            }
            out.reserve(size as usize);
        }
        render(Output::Write(&mut out));
        unsafe { out.into_string() }
    }
}
