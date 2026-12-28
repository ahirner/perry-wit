pub(crate) type Register = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Action {
    Assign(Register, Register),
    Read(Register, Register),
    Write(Register, Register),
    Return(Register),
    Throw(Register),
    Escape(Register),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    Local(Register),
    Receiver,
    Result,
    Exception,
    Outside,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Flow<T> {
    pub(crate) source: T,
    pub(crate) target: T,
}

pub(crate) struct Binding<'a, T> {
    pub(crate) places: &'a [T],
    pub(crate) receiver: T,
    pub(crate) result: T,
    pub(crate) thrown: T,
    pub(crate) escaped: T,
}

impl Action {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures summarizes(self, out)))]
    pub(crate) fn summarize(self) -> Flow<Place> {
        use Place::*;
        let (source, target) = match self {
            Self::Assign(x, y) | Self::Read(x, y) | Self::Write(x, y) => (y, Local(x)),
            Self::Return(x) => (x, Result),
            Self::Throw(x) => (x, Exception),
            Self::Escape(x) => (x, Outside),
        };
        Flow {
            source: Local(source),
            target,
        }
    }
}

impl<T: Copy> Binding<'_, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.env().lookup(place)))]
    fn resolve(&self, place: Place) -> Option<T> {
        Some(match place {
            Place::Local(i) => *self.places.get(i)?,
            Place::Receiver => self.receiver,
            Place::Result => self.result,
            Place::Exception => self.thrown,
            Place::Outside => self.escaped,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures bound(self.env(), flow, out)))]
    pub(crate) fn compose(&self, flow: Flow<Place>) -> Option<Flow<T>> {
        Some(Flow {
            source: self.resolve(flow.source)?,
            target: self.resolve(flow.target)?,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures evaluates(self.env(), action, out)))]
    pub(crate) fn apply_summary(&self, action: Action) -> Option<Flow<T>> {
        self.compose(action.summarize())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures forall |e:Flow<Place>| #[trigger] evaluates(inner.env(), action, Some(e)) ==> bound(self.env(), e, out), forall |d: Env<T>| #[trigger] chain(inner.env(), self.env(), d) ==> evaluates(d, action, out)))]
    pub(crate) fn through(&self, inner: &Binding<'_, Place>, action: Action) -> Option<Flow<T>> {
        let edge = inner.apply_summary(action);
        let out = match edge {
            None => None,
            Some(flow) => self.compose(flow),
        };
        proof_decl! { substitute(action, inner.env(), self.env(), edge, out); }
        out
    }
}
