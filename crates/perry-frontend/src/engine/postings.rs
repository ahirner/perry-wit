/// Short posting lists stay inside the index.
pub(super) type Offsets = Postings<usize>;

pub(super) enum Postings<T> {
    Empty,
    One(T),
    Two([T; 2]),
    Many(Vec<T>),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Copy> Postings<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==Seq::<T>::empty()))]
    pub(super) fn empty() -> Self {
        Self::Empty
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out@==self@))]
    pub(super) fn as_slice(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(i) => std::slice::from_ref(i),
            Self::Two(pair) => pair,
            Self::Many(v) => v.as_slice(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@==old(self)@.push(i)))]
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
        proof_decl! { assert(self@ =~= old(self)@.push(i)); }
    }
}
