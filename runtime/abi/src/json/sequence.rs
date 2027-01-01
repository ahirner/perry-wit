use crate::layout::descriptor::Repr;

/// The empty schema rejects every present value. Its second word specifies
/// the carrier for null, undefined and omission.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(
    ensures forall |a| !(target is Integer) ==> #[trigger] reads_marker(empty_detail(target), target, a),
    returns empty_detail(target)))]
pub fn empty_detail(target: Repr) -> u32 {
    match target {
        Repr::Bool => 1,
        Repr::Ref => 2,
        _ => 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns empty_repr(detail)))]
pub fn empty_repr(detail: u32) -> Repr {
    match detail {
        1 => Repr::Bool,
        2 => Repr::Ref,
        _ => Repr::F64,
    }
}

/// The required count includes any suffix after the rest element.
/// A rest index equal to the number of fields closes the tuple.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Bounds {
    pub required: u32,
    pub rest: u32,
}

#[repr(u32)]
#[derive(Clone, Copy)]
pub enum Event {
    Item,
    Hole,
    End,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bounds {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.required == width && out.rest == width))]
    pub fn fixed(width: u32) -> Self {
        Self {
            required: width,
            rest: width,
        }
    }

    /// The cursor needs a length only for a rest with a fixed suffix.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == (self.rest + 1 >= width)))]
    pub fn streaming(self, width: usize) -> bool {
        self.rest as usize >= width.saturating_sub(1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == step(fields@, self, index as int, length as int, event)))]
    pub fn next(self, fields: &[u32], index: usize, length: usize, event: Event) -> u32 {
        let start = self.rest as usize;
        let width = fields.len();
        if let Event::End = event {
            return if index >= self.required as usize && (start < width || index <= width) {
                1
            } else {
                0
            };
        }
        let slot = if index < start {
            index
        } else if index >= length {
            start
        } else {
            start.max(width.saturating_sub(length - index))
        };
        if let Event::Hole = event {
            let suffix = width.saturating_sub(start).saturating_sub(1);
            if slot > start || index < (self.required as usize).saturating_sub(suffix) {
                return 0;
            }
        }
        fields.get(slot).copied().unwrap_or(0)
    }
}
