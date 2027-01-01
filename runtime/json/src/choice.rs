//! Overlapping JSON alternatives can convert different parts of the same input to bigint.
use alloc::{
    boxed::Box,
    collections::{BTreeMap, BinaryHeap},
    vec::Vec,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Field(&'static [u8]),
    Index(u32),
}

type Paths = Vec<Vec<Key>>;
type Answer = (Paths, u32);

#[derive(Default)]
struct Trial {
    paths: Paths,
    best: Option<Answer>,
}

#[derive(Default)]
pub(crate) struct Ranking {
    stack: Vec<Trial>,
    memo: BTreeMap<(u32, u32), Answer>,
}

type State = Option<Box<Ranking>>;

fn deliver(stack: &mut [Trial], (paths, result): &Answer) -> u32 {
    if let Some(parent) = stack.last_mut() {
        parent.paths.extend_from_slice(paths);
    }
    *result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_ranked_known(state: &mut State, schema: u32, value: u32) -> u32 {
    let ranking = state.get_or_insert_default();
    if let Some(answer) = ranking.memo.get(&(schema, value)) {
        return deliver(&mut ranking.stack, answer);
    }
    ranking.stack.push(Trial::default());
    u32::MAX
}

fn conversions(state: &mut State) -> Option<&mut Paths> {
    Some(&mut state.as_mut()?.stack.last_mut()?.paths)
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_json_integer(state: &mut State) {
    if let Some(paths) = conversions(state) {
        paths.push(Vec::new());
    }
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_json_mark(state: &mut State) -> usize {
    conversions(state).map_or(0, |paths| paths.len())
}

/// # Safety
/// A non-null key is a guest string that remains live for this decode.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn perry_json_prefix(
    state: &mut State,
    mark: usize,
    key: *mut u8,
    index: u32,
) {
    if let Some(paths) = conversions(state)
        && paths.len() > mark
    {
        let key = if key.is_null() {
            Key::Index(index)
        } else {
            Key::Field(unsafe { perry_rt_sys::bytes(key) })
        };
        for path in &mut paths[mark..] {
            path.insert(0, key);
        }
    }
}

/// A failed alternative returns MAX to retry. Zero ends the search. A boxed match
/// wins immediately if it converts no integers, otherwise compare its paths.
#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_ranked_checked(
    state: &mut State,
    schema: u32,
    value: u32,
    result: u32,
) -> u32 {
    let state = state.as_mut().expect("active JSON decoder");
    let Trial { paths, best } = state.stack.last_mut().expect("active JSON choice");
    let chosen = match result {
        0 => best.take().unwrap_or_default(),
        u32::MAX => {
            paths.clear();
            return u32::MAX;
        }
        _ if paths.is_empty() => (Vec::new(), result),
        _ => {
            // Heap sort keeps the guest stack bounded independently of the input.
            let sorted = BinaryHeap::from(core::mem::take(paths)).into_sorted_vec();
            if best.as_ref().is_none_or(|(prior, _)| sorted < *prior) {
                *best = Some((sorted, result));
            }
            return u32::MAX;
        }
    };
    state.stack.pop();
    if state.stack.is_empty() {
        return chosen.1;
    }
    let result = deliver(&mut state.stack, &chosen);
    state.memo.insert((schema, value), chosen);
    result
}

#[unsafe(no_mangle)]
pub(crate) extern "C" fn perry_ranked_finish(state: &mut State) {
    *state = None;
}
