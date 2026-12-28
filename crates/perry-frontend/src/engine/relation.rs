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

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures bound(self.env(), flow, out),composes(self.env(),flow,out)))]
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
}

pub(crate) struct Call<'a, T> {
    pub(crate) caller: Binding<'a, T>,
    pub(crate) arguments: &'a [Register],
    pub(crate) spread: Option<Register>,
    pub(crate) rest: Option<Register>,
    pub(crate) receiver: Option<Register>,
    pub(crate) result: Register,
    pub(crate) callee: Binding<'a, T>,
    pub(crate) parameters: &'a [Register],
    pub(crate) undefined: T,
}

impl<T: Copy> Call<'_, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires self.count() <= usize::MAX, ensures out == self.count()))]
    pub(crate) fn len(&self) -> usize {
        let p = self.parameters.len();
        let a = self.arguments.len();
        let rest = if self.rest.is_some() && a > p {
            a - p
        } else {
            0
        };
        let spread = if self.spread.is_some() {
            (if a < p { p - a } else { 0 }) + self.rest.is_some() as usize
        } else {
            0
        };
        4 + p + rest + spread
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires i < self.count(), ensures out.is_some() == self.defined(i as int), forall |s:T,t:T| out==Some(Flow{source:s,target:t}) <==> (self.defined(i as int) && #[trigger] self.links(i as int,s,t))))]
    pub(crate) fn connection(&self, i: usize) -> Option<Flow<T>> {
        let (source, target) = match i {
            0 => (self.callee.result, *self.caller.places.get(self.result)?),
            1 => (self.callee.thrown, self.caller.thrown),
            2 => (self.callee.escaped, self.caller.escaped),
            3 => (
                match self.receiver {
                    Some(at) => *self.caller.places.get(at)?,
                    None => self.undefined,
                },
                self.callee.receiver,
            ),
            _ => {
                let n = i - 4;
                let p = self.parameters.len();
                let a = self.arguments.len();
                let (arg, param) = if n < p {
                    (self.arguments.get(n).copied(), self.parameters[n])
                } else if n < a {
                    (Some(self.arguments[n]), self.rest?)
                } else {
                    let k = if a < p { a + (n - p) } else { p };
                    let dst = if k < p {
                        self.parameters[k]
                    } else {
                        self.rest?
                    };
                    (Some(self.spread?), dst)
                };
                let value = match arg {
                    Some(r) => *self.caller.places.get(r)?,
                    None => self.undefined,
                };
                (value, *self.callee.places.get(param)?)
            }
        };
        Some(Flow { source, target })
    }
}
