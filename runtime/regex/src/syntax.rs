//! Maps the supported ECMAScript literal syntax to Rust regex syntax.

use super::{Captures, Error, ParsedRegex, Ranges, Result};
use alloc::{boxed::Box, format, string::String};
use perry_abi::layout::regex::MAX_CAPTURES;
use regex_syntax::{
    ast::{self, Ast, GroupKind},
    hir::{HirKind, translate::Translator},
};

const SPACE: &str =
    r"\x09-\x0D\x20\u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}";

pub fn parse(pattern: &str, flags: &str) -> Result<ParsedRegex> {
    let mut seen = 0u8;
    for flag in flags.chars() {
        let bit = match flag {
            'u' => 1,
            's' => 2,
            'g' => 4,
            'i' => 8,
            _ => {
                return Err(Error::Unsupported(
                    "Regex search supports only the u, s, g, and i flags".into(),
                ));
            }
        };
        require!(seen & bit == 0, "Duplicate regex flags");
        seen |= bit;
    }
    let mut output = String::new();
    if seen & 8 != 0 {
        output.push_str("(?i)");
    }
    let mut chars = pattern.chars();
    let mut in_class = false;
    while let Some(character) = chars.next() {
        match character {
            '[' if in_class => output.push_str(r"\["),
            '[' => {
                if chars.as_str().starts_with(']') {
                    chars.next();
                    output.push_str(r"[^\s\S]");
                    continue;
                }
                if chars.as_str().starts_with("^]") {
                    chars.next();
                    chars.next();
                    output.push_str(r"[\s\S]");
                    continue;
                }
                in_class = true;
                output.push('[');
            }
            ']' => {
                in_class = false;
                output.push(']');
            }
            '&' | '-' | '~' if in_class && chars.as_str().starts_with(character) => {
                return Err(Error::Unsupported(
                    "Regex character-class set operators are unsupported".into(),
                ));
            }
            '(' if !in_class && chars.as_str().starts_with('?') => {
                output.push('(');
                let prefix = chars.as_str();
                if let Some(name) = prefix
                    .strip_prefix("?<")
                    .filter(|s| !s.starts_with(['=', '!']))
                {
                    let (header, rest) =
                        name.split_at(name.find('>').map_or(name.len(), |end| end + 1));
                    output.push_str("?<");
                    output.push_str(header);
                    chars = rest.chars();
                } else if !prefix.starts_with("?:") {
                    return Err(Error::Unsupported(
                        "Regex lookaround and inline flags are unsupported".into(),
                    ));
                }
            }
            '.' if !in_class => output.push_str(if flags.contains('s') {
                r"[\s\S]"
            } else {
                r"[^\n\r\u{2028}\u{2029}]"
            }),
            '\\' => {
                let escaped = chars
                    .next()
                    .ok_or_else(|| Error::Unsupported("Unfinished regex escape".into()))?;
                match escaped {
                    'd' | 'D' | 'w' | 'W' | 's' | 'S' => {
                        let body = match escaped.to_ascii_lowercase() {
                            'd' => "0-9",
                            'w' => "A-Za-z0-9_",
                            _ => SPACE,
                        };
                        output.push('[');
                        if escaped.is_ascii_uppercase() {
                            output.push('^');
                        }
                        output.push_str(body);
                        output.push(']');
                    }
                    'b' if in_class => output.push_str(r"\x08"),
                    'b' if !in_class => output.push_str(r"(?-u:\b)"),
                    'B' if !in_class => output.push_str(r"(?-u:\B)"),
                    '0' => {
                        require!(
                            !chars
                                .as_str()
                                .as_bytes()
                                .first()
                                .is_some_and(u8::is_ascii_digit),
                            "Regex octal escapes are unsupported"
                        );
                        output.push_str(r"\x00");
                    }
                    'u' => {
                        let braced = chars.as_str().strip_prefix('{');
                        let mut code = if let Some(digits) = braced {
                            require!(
                                flags.contains('u'),
                                "Braced Unicode regex escapes require the u flag"
                            );
                            let (hex, rest) = digits.split_once('}').ok_or_else(|| {
                                Error::Unsupported("Unfinished regex Unicode escape".into())
                            })?;
                            chars = rest.chars();
                            u32::from_str_radix(hex, 16).map_err(|_| {
                                Error::Unsupported("Invalid regex Unicode escape".into())
                            })?
                        } else {
                            read_hex(&mut chars, 4)?
                        };
                        if braced.is_none() && (0xD800..=0xDBFF).contains(&code) {
                            if let Some(mut tail) =
                                chars.as_str().strip_prefix(r"\u").map(str::chars)
                                && let low = read_hex(&mut tail, 4)?
                                && (0xDC00..=0xDFFF).contains(&low)
                            {
                                chars = tail;
                                code = 0x10000 + ((code - 0xD800) << 10) + low - 0xDC00;
                            } else if in_class && !flags.contains('u') {
                                // An isolated lead unit selects a block of 1024 scalars.
                                let mut end = code;
                                if let Some(rest) = chars.as_str().strip_prefix(r"-\u") {
                                    chars = rest.chars();
                                    end = read_hex(&mut chars, 4)?;
                                    require!(
                                        (code..=0xDBFF).contains(&end),
                                        "Invalid lead surrogate range"
                                    );
                                }
                                let first = 0x10000 + ((code - 0xD800) << 10);
                                let last = 0x103FF + ((end - 0xD800) << 10);
                                output.push_str(&format!(r"[\u{{{first:X}}}-\u{{{last:X}}}]"));
                                continue;
                            } else {
                                return Err(Error::Unsupported(
                                    "Unpaired surrogate in regex escape".into(),
                                ));
                            }
                        }
                        require!(
                            char::from_u32(code).is_some(),
                            "Invalid scalar or unpaired surrogate in regex escape"
                        );
                        output.push_str(&format!(r"\u{{{code:X}}}"));
                    }
                    'x' => {
                        let code = read_hex(&mut chars, 2)?;
                        output.push_str(&format!(r"\u{{{code:X}}}"));
                    }
                    'n' | 'r' | 't' | 'f' | 'v' | '.' | '*' | '+' | '?' | '^' | '$' | '\\'
                    | '[' | ']' | '{' | '}' | '(' | ')' | '/' | '|' | '-' => {
                        output.push('\\');
                        output.push(escaped);
                    }
                    _ => {
                        return Err(Error::Unsupported(format!(
                            "Unsupported regex escape: \\{escaped}"
                        )));
                    }
                }
            }
            _ => output.push(character),
        }
    }
    let mut ast = ast::parse::Parser::new()
        .parse(&output)
        .map_err(Error::build)?;
    let mut captures = Captures::default();
    captures.collect(&mut ast)?;
    let hir = Translator::new()
        .translate(&output, &ast)
        .map_err(Error::build)?;
    let mut body = &hir;
    let mut outer = 0;
    while let HirKind::Capture(group) = body.kind() {
        outer += 1;
        body = &group.sub;
    }
    // When every group encloses the whole pattern, the DFA already gives all ranges.
    let ranges = if outer == captures.count {
        Ranges::Whole
    } else {
        require!(
            usize::from(captures.count) <= MAX_CAPTURES,
            "Regex has {} capture groups; at most {MAX_CAPTURES} are supported",
            captures.count
        );
        Ranges::Program
    };
    Ok(ParsedRegex {
        hir,
        ranges,
        captures,
    })
}

impl Captures {
    fn collect(&mut self, ast: &mut Ast) -> Result<()> {
        use ast::{RepetitionKind::*, RepetitionRange::*};
        let children = match ast {
            Ast::Group(group) => {
                if let Some(slot) = group.capture_index() {
                    self.count = u8::try_from(slot).map_err(|_| {
                        Error::Unsupported("Regex has more than 255 capture groups".into())
                    })?;
                    if let GroupKind::CaptureName { name, .. } = &group.kind {
                        self.names.push((slot as usize, name.name.clone()));
                    }
                }
                return self.collect(&mut group.ast);
            }
            Ast::Repetition(rep) => {
                let first = self.count;
                self.collect(&mut rep.ast)?;
                // RepeatMatcher clears all enclosed groups on entry, even for (?:...).
                // A synthetic capture carries the bit mask through Thompson compilation.
                if !matches!(
                    rep.op.kind,
                    ZeroOrOne | Range(Exactly(0..=1) | Bounded(_, 0..=1))
                ) && first < self.count
                    && usize::from(self.count) <= MAX_CAPTURES
                    && !(first + 1 == self.count
                        && matches!(&*rep.ast, Ast::Group(g) if g.is_capturing()))
                {
                    let mask = (1u32 << self.count) - (1u32 << first);
                    let span = *rep.ast.span();
                    let body = core::mem::replace(&mut *rep.ast, Ast::empty(span));
                    *rep.ast = Ast::group(ast::Group {
                        span,
                        kind: GroupKind::CaptureIndex(MAX_CAPTURES as u32 + mask),
                        ast: Box::new(body),
                    });
                }
                return Ok(());
            }
            Ast::Alternation(alt) => &mut alt.asts,
            Ast::Concat(seq) => &mut seq.asts,
            _ => return Ok(()),
        };
        for child in children {
            self.collect(child)?;
        }
        Ok(())
    }
}

fn read_hex(chars: &mut impl Iterator<Item = char>, count: usize) -> Result<u32> {
    let mut code = 0u32;
    for _ in 0..count {
        let digit = chars
            .next()
            .and_then(|c| c.to_digit(16))
            .ok_or_else(|| Error::Unsupported("Invalid regex Unicode escape".into()))?;
        code = code * 16 + digit;
    }
    Ok(code)
}
