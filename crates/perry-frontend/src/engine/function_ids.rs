use super::BitSet;

pub(super) struct FunctionIds {
    last: u32,
    given: BitSet,
}

impl FunctionIds {
    pub(super) fn after(last: u32) -> Self {
        Self {
            last,
            given: BitSet::default(),
        }
    }

    pub(super) fn next(&mut self, original: Option<u32>) -> Option<u32> {
        let id = match original {
            Some(id) if !self.given.contains(id as usize) => id,
            _ => {
                self.last = self.last.checked_add(1)?;
                self.last
            }
        };
        self.given.insert(id as usize);
        Some(id)
    }
}
