use pliron::r#type::TypeHandle;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Position {
    Cell(usize),
    Environment(TypeHandle),
}

pub(super) struct Layouts {
    parent: Vec<usize>,
    environments: HashMap<TypeHandle, usize>,
}

impl Default for Layouts {
    fn default() -> Self {
        Self {
            parent: Vec::new(),
            environments: HashMap::new(),
        }
    }
}
impl Layouts {
    pub(super) fn key(&self, ty: TypeHandle, i: usize) -> (TypeHandle, usize) {
        (ty, self.root(i))
    }

    pub(super) fn allocate(&mut self) -> usize {
        let i = self.parent.len();
        self.parent.push(i);
        i
    }

    pub(super) fn root(&self, i: usize) -> usize {
        let mut j = i;
        while self.parent[j] != j {
            j = self.parent[j];
        }
        j
    }

    pub(super) fn compress(&mut self, i: usize) -> usize {
        let mut current = i;
        loop {
            let next = self.parent[current];
            let after = self.parent[next];
            if after == next {
                return next;
            }
            self.parent[current] = after;
            current = after;
        }
    }

    pub(super) fn require(&mut self, i: usize, peer: Position) -> Option<(usize, usize)> {
        let j = match peer {
            Position::Cell(k) => k,
            Position::Environment(ty) => *self.environments.entry(ty).or_insert(i),
        };
        let a = self.compress(i);
        let b = self.compress(j);
        if a == b {
            return None;
        }
        let (root, retired) = if a < b { (a, b) } else { (b, a) };
        self.parent[retired] = root;
        Some((root, retired))
    }
}
