#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.word_proof", format, verifier = "succ")
)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum WordProof {
    FitsWord,
    FitsWide,
    General,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WordProof {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.preserves(signed, bounds)))]
    fn classify(signed: bool, bounds: Option<(i128, i128)>) -> Self {
        match bounds {
            None => Self::General,
            Some((lo, hi)) => {
                let (min, max) = if signed {
                    (i32::MIN as i128, i32::MAX as i128)
                } else {
                    (0i128, u32::MAX as i128)
                };
                if lo >= min && hi <= max {
                    Self::FitsWord
                } else if lo >= -4_611_686_018_427_387_904 && hi <= 4_611_686_018_427_387_904 {
                    Self::FitsWide
                } else {
                    Self::General
                }
            }
        }
    }
}

type Bounds = Option<(i128, i128)>;

#[cfg_attr(
    not(verus_keep_ghost),
    pliron::derive::pliron_attr(name = "perry.word_operands", format, verifier = "succ")
)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(crate) struct WordOperands {
    first: WordProof,
    second: WordProof,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WordOperands {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out.current(signed,left,right)))]
    pub(crate) fn new(signed: bool, left: Bounds, right: Bounds) -> Self {
        Self {
            first: WordProof::classify(signed, left),
            second: WordProof::classify(signed, right),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.selected(index)))]
    pub(crate) fn at(self, index: usize) -> WordProof {
        match index {
            0 => self.first,
            1 => self.second,
            _ => WordProof::General,
        }
    }
}
