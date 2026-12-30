use crate::engine::postings::Offsets;
/// A choice survives when neither it nor anything it requires is ruled out.
pub(super) struct Dependencies {
    users: Vec<Offsets>,
    allowed: Vec<bool>,
    work: Vec<usize>,
}

impl Dependencies {
    pub(super) fn new(n: usize) -> Self {
        let mut users = Vec::with_capacity(n);
        for _i in 0..n {
            users.push(Offsets::empty());
        }
        Self {
            users,
            allowed: vec![true; n],
            work: Vec::new(),
        }
    }

    pub(super) fn constrain(&mut self, i: usize, permitted: bool) {
        if !permitted && self.allowed[i] {
            self.allowed[i] = false;
            self.work.push(i);
        }
    }

    pub(super) fn require(&mut self, i: usize, j: usize) {
        self.users[j].push(i);
    }

    pub(super) fn greatest(mut self) -> Vec<bool> {
        let mut cursor = 0;
        while cursor < self.work.len() {
            let at = self.work[cursor];
            let readers = self.users[at].as_slice();
            for i in 0..readers.len() {
                let parent = readers[i];
                if self.allowed[parent] {
                    self.allowed[parent] = false;
                    self.work.push(parent);
                }
            }
            cursor += 1;
        }
        self.allowed
    }
}
