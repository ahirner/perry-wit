//! Bounded literal regexes compiled into immutable forward and reverse DFA tables.
use super::{Error, ParsedRegex, Ranges, Result};
use alloc::{collections::BTreeMap, format, vec, vec::Vec};
use perry_abi::layout::regex::{
    CAPTURE_PROGRAM, GLOBAL, GROUP_COUNT, LookCode, MAX_CAPTURES, MAX_STATES, NAMES_OFFSET,
    NFA_HEADER, NfaOp, PROGRAM_HEADER, REVERSE_OFFSET,
};
use regex_automata::{
    Anchored, MatchKind,
    dfa::{Automaton, StartKind, dense},
    nfa::thompson::{self, State},
    util::{look::Look, primitives::StateID, start},
};

/// The alphabet callback receives the address field offset and its 256 byte classes.
pub fn compile(
    parsed: &ParsedRegex,
    global: bool,
    mut alphabet: impl FnMut(usize, Vec<u8>) -> u32,
) -> Result<Vec<u8>> {
    let group_count = table_len::<u16>(1 + parsed.captures.count as usize)?;
    let config = thompson::Config::new().nfa_size_limit(Some(1024 * 1024));
    let nfa = |config| {
        thompson::Compiler::new()
            .configure(config)
            .build_from_hir(&parsed.hir)
            .map_err(Error::build)
    };
    let mut bytes = vec![0; PROGRAM_HEADER];
    bytes[GROUP_COUNT..GROUP_COUNT + 2].copy_from_slice(&group_count.to_le_bytes());
    let forward = nfa(match parsed.ranges {
        Ranges::Whole => config.clone().which_captures(thompson::WhichCaptures::None),
        Ranges::Program => config.clone(),
    })?;
    write_dfa(&mut alphabet, &mut bytes, &forward, Anchored::No)?;
    let props = parsed.hir.properties();
    let reverse = if let Some(width) = props
        .minimum_len()
        .filter(|w| Some(*w) == props.maximum_len())
        .and_then(|w| i32::try_from(w).ok())
    {
        !width
    } else {
        let offset = table_len::<i32>(bytes.len())?;
        let reverse = nfa(config
            .reverse(true)
            .which_captures(thompson::WhichCaptures::None))?;
        write_dfa(&mut alphabet, &mut bytes, &reverse, Anchored::Yes)?;
        offset
    };
    bytes[REVERSE_OFFSET..REVERSE_OFFSET + 4].copy_from_slice(&reverse.to_le_bytes());
    bytes[GLOBAL] = u8::from(global);
    if matches!(parsed.ranges, Ranges::Program) {
        let offset = table_len::<u32>(bytes.len())?;
        bytes[CAPTURE_PROGRAM..CAPTURE_PROGRAM + 4].copy_from_slice(&offset.to_le_bytes());
        write_nfa(&mut bytes, &forward)?;
    }
    let names_offset = table_len::<u32>(bytes.len())?;
    bytes[NAMES_OFFSET..NAMES_OFFSET + 4].copy_from_slice(&names_offset.to_le_bytes());
    for (slot, name) in &parsed.captures.names {
        bytes.extend(table_len::<u16>(*slot)?.to_le_bytes());
        let name_len = u16::try_from(name.len())
            .map_err(|_| Error::Unsupported("Regex capture group name is too long".into()))?;
        bytes.extend(name_len.to_le_bytes());
        bytes.extend(name.as_bytes());
    }
    bytes.extend(0u16.to_le_bytes());
    Ok(bytes)
}

/// Append rows in discovery order. Transitions are 16-bit byte offsets from the first row.
fn write_dfa(
    alphabet: &mut impl FnMut(usize, Vec<u8>) -> u32,
    bytes: &mut Vec<u8>,
    nfa: &thompson::NFA,
    anchored: Anchored,
) -> Result<()> {
    let (start, kind) = if anchored == Anchored::Yes {
        (StartKind::Anchored, MatchKind::All)
    } else {
        (StartKind::Unanchored, MatchKind::LeftmostFirst)
    };
    let config = dense::Config::new()
        .minimize(true)
        .dfa_size_limit(Some(4 * 1024 * 1024))
        .determinize_size_limit(Some(8 * 1024 * 1024))
        .start_kind(start)
        .match_kind(kind);
    let dfa = dense::Builder::new()
        .configure(config)
        .build_from_nfa(nfa)
        .map_err(Error::build)?;
    let classes = dfa.byte_classes();
    let end_column = table_len::<u16>(classes.alphabet_len() * 2)?;
    bytes.extend(end_column.to_le_bytes());
    let stride = usize::from(end_column) + 2;
    let mut states = Vec::new();
    let mut indices = BTreeMap::new();
    let mut offset = |states: &mut Vec<StateID>, state| {
        let index = indices.entry(state).or_insert_with(|| {
            states.push(state);
            states.len() - 1
        });
        u16::try_from(*index * stride)
            .map_err(|_| Error::Unsupported("Regex state table exceeds size limit".into()))
    };
    for adjacent in [None, Some(b'a'), Some(b' ')] {
        let start = dfa
            .start_state(
                &start::Config::new()
                    .anchored(anchored)
                    .look_behind(adjacent),
            )
            .map_err(Error::build)?;
        bytes.extend(offset(&mut states, start)?.to_le_bytes());
    }
    let alphabet = alphabet(
        bytes.len(),
        (0..=u8::MAX).map(|byte| classes.get(byte)).collect(),
    );
    bytes.extend(alphabet.to_le_bytes());
    let mut index = 0;
    while let Some(&state) = states.get(index) {
        index += 1;
        require!(
            !dfa.is_quit_state(state),
            "Regex requires an unsupported runtime fallback"
        );
        let flags =
            u16::from(dfa.is_match_state(state)) | (u16::from(dfa.is_dead_state(state)) << 1);
        bytes.extend(flags.to_le_bytes());
        for unit in classes.representatives(..) {
            let next = match unit.as_u8() {
                Some(byte) => dfa.next_state(state, byte),
                None => dfa.next_eoi_state(state),
            };
            bytes.extend(offset(&mut states, next)?.to_le_bytes());
        }
    }
    Ok(())
}

fn table_len<T: TryFrom<usize>>(value: usize) -> Result<T> {
    T::try_from(value).map_err(|_| Error::Unsupported("Regex table exceeds size limit".into()))
}

fn write_nfa(body: &mut Vec<u8>, nfa: &thompson::NFA) -> Result<()> {
    let states = nfa.states();
    require!(
        states.len() <= MAX_STATES,
        "Regex capture program exceeds {MAX_STATES} states"
    );
    let header = body.len();
    body.extend(table_len::<u16>(states.len())?.to_le_bytes());
    body.extend(table_len::<u16>(nfa.start_anchored().as_usize())?.to_le_bytes());
    let instructions = header + NFA_HEADER + states.len() * 2;
    body.resize(instructions, 0);
    for (id, state) in states.iter().enumerate() {
        let offset = u16::try_from(body.len() - instructions).map_err(|_| {
            Error::Unsupported("Regex capture program exceeds bytecode size limit".into())
        })?;
        let slot = header + NFA_HEADER + id * 2;
        body[slot..slot + 2].copy_from_slice(&offset.to_le_bytes());
        match *state {
            State::Fail => body.push(NfaOp::Fail as u8),
            State::ByteRange { trans } => write_ranges(body, core::iter::once(trans))?,
            State::Sparse(ref sparse) => write_ranges(body, sparse.transitions.iter().copied())?,
            State::Dense(ref dense) => {
                let mut start = 0;
                let ranges = dense.transitions.chunk_by(|a, b| a == b).filter_map(|run| {
                    let next = run[0];
                    let lo = start;
                    start += run.len();
                    (next != StateID::ZERO).then_some(thompson::Transition {
                        start: lo as u8,
                        end: (start - 1) as u8,
                        next,
                    })
                });
                write_ranges(body, ranges)?;
            }
            State::Look { look, next } => {
                let code = match look {
                    Look::Start => LookCode::Start,
                    Look::End => LookCode::End,
                    Look::StartLF => LookCode::StartLine,
                    Look::EndLF => LookCode::EndLine,
                    Look::WordAscii => LookCode::WordBoundary,
                    Look::WordAsciiNegate => LookCode::NotWordBoundary,
                    Look::WordStartAscii => LookCode::WordStart,
                    Look::WordEndAscii => LookCode::WordEnd,
                    other => {
                        return Err(Error::Unsupported(format!(
                            "Unsupported regex look assertion: {other:?}"
                        )));
                    }
                };
                body.push(NfaOp::Look as u8);
                body.push(code as u8);
                body.extend(table_len::<u16>(next.as_usize())?.to_le_bytes());
            }
            State::Union { ref alternates } => {
                body.push(NfaOp::Union as u8);
                for &alt in alternates.iter() {
                    body.extend(table_len::<u16>(alt.as_usize())?.to_le_bytes());
                }
            }
            State::BinaryUnion { alt1, alt2 } => {
                body.push(NfaOp::Union as u8);
                body.extend(table_len::<u16>(alt1.as_usize())?.to_le_bytes());
                body.extend(table_len::<u16>(alt2.as_usize())?.to_le_bytes());
            }
            State::Capture {
                next,
                slot,
                group_index,
                ..
            } => {
                let group = group_index.as_usize();
                if group > MAX_CAPTURES {
                    let mask = if slot.as_usize().is_multiple_of(2) {
                        table_len::<u8>(group - MAX_CAPTURES)?
                    } else {
                        0
                    };
                    body.extend([NfaOp::Reset as u8, mask]);
                } else {
                    body.extend([NfaOp::Capture as u8, table_len::<u8>(slot.as_usize())?]);
                }
                body.extend(table_len::<u16>(next.as_usize())?.to_le_bytes());
            }
            State::Match { .. } => body.push(NfaOp::Match as u8),
        }
    }
    Ok(())
}

fn write_ranges(
    bytes: &mut Vec<u8>,
    ranges: impl Iterator<Item = thompson::Transition>,
) -> Result<()> {
    bytes.push(NfaOp::Ranges as u8);
    for range in ranges {
        bytes.extend([range.start, range.end]);
        bytes.extend(table_len::<u16>(range.next.as_usize())?.to_le_bytes());
    }
    Ok(())
}
