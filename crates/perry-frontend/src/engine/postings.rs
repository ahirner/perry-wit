/// Short posting lists stay inside the index.
pub(super) type Offsets = Postings<usize>;

pub(super) enum Postings<T> {
    Empty,
    One(T),
    Two([T; 2]),
    Many(Vec<T>),
}

impl<T: Copy> Postings<T> {
    pub(super) fn empty() -> Self {
        Self::Empty
    }

    pub(super) fn as_slice(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(i) => std::slice::from_ref(i),
            Self::Two(pair) => pair,
            Self::Many(v) => v.as_slice(),
        }
    }

    pub(super) fn push(&mut self, i: T) {
        match self {
            Self::Empty => *self = Self::One(i),
            Self::One(a) => *self = Self::Two([*a, i]),
            Self::Two(pair) => {
                let mut v = Vec::with_capacity(4);
                v.push(pair[0]);
                v.push(pair[1]);
                v.push(i);
                *self = Self::Many(v);
            }
            Self::Many(v) => v.push(i),
        }
    }
}
