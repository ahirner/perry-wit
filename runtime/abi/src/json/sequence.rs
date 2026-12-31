/// JSON arrays have a value at every index. Uncertain input or a later deletion
/// needs an array with its own length and presence bits.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (width == Some(arity))))]
pub fn fixed(arity: usize, width: Option<usize>) -> bool {
    matches!(width, Some(n) if n == arity)
}

#[repr(C)]
pub struct Position {
    pub schema: u32,
    pub required: u32,
}

#[derive(Clone, Copy)]
pub enum Event {
    Item,
    Hole,
    End,
}

/// A position consumes either its declared schema or the tail schema. End
/// checks just those declarations the input did not reach.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == step(prefix@, tail, index as int, event)))]
pub fn next(prefix: &[Position], tail: u32, index: usize, event: Event) -> Option<u32> {
    if index >= prefix.len() {
        return Some(tail);
    }
    if let Event::End = event {
        #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant forall |k:int| index <= k < index + it.index@ ==> #[trigger] prefix@[k].required == 0))]
        for i in index..prefix.len() {
            if prefix[i].required != 0 {
                return None;
            }
        }
    }
    let here = &prefix[index];
    if matches!(event, Event::Hole) && here.required != 0 {
        return None;
    }
    Some(here.schema)
}
