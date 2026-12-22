verus! {
#[verifier::bit_vector]
proof fn stack_encoding(a: u32)
    ensures (a & ERROR_STACK == ERROR_STACK) == (a & ACCESSOR != 0 && a & NATIVE_FIELD != 0),
{}

impl Entry {
    pub(super) open spec fn is_accessor(self) -> bool { self.attributes & ACCESSOR != 0 }
    pub(super) open spec fn stack(self) -> bool { self.is_accessor() && self.attributes & NATIVE_FIELD != 0 }
}

pub(super) trait Model<N>: Sized {
    spec fn heap(&self) -> Heap<N>;
    spec fn raised(&self) -> Seq<Fault<N>>;
}

pub(super) open spec fn object(tag: u32) -> bool {
    matches!(tag, OBJECT|ARRAY|FUNCTION|VIEW|EXCEPTION|ITERATOR)
}

pub(super) enum Fault<N> {
    Read(Json, N),
    Key(Json, bool),
}

pub(super) open spec fn guarded<N, M: Model<N>>(a: &M, b: &M, v: Json, n: N) -> bool {
    &&& a.heap() == b.heap()
    &&& b.raised() == if a.heap().live(v) { a.raised() } else { a.raised().push(Fault::Read(v, n)) }
}

pub(super) closed spec fn resolves<N, M: Model<N>>(a: &M, b: &M, v: Json, n: N, mode: Read, slot: Json) -> bool {
    let h = a.heap();
    let failed = a.raised().len() != b.raised().len();
    let getter = h.accessor(slot, false);
    &&& guarded(a, b, v, n)
    &&& !h.live(v) ==> slot == null_mut()
    &&& h.well_formed() ==> forall |receiver: Json|
        #[trigger] h.get(v, n, receiver, mode) == if failed { Completion::Nullish }
            else if getter@.addr != 0 { Completion::Invoke(getter, receiver) }
            else { Completion::Value(slot) }
}

pub(super) open spec fn before_key<N, M: Model<N>>(a: &M, b: &M, v: Json, key: Json, write: bool) -> bool {
    &&& a.heap() == b.heap()
    &&& b.raised() == if !a.heap().live(v) && object((a.heap().tag)(key)) {
        a.raised().push(Fault::Key(v, write))
    } else { a.raised() }
}

#[verifier::reject_recursive_types(N)]
pub(super) struct Heap<N> {
    pub(super) tag: spec_fn(Json) -> u32,
    pub(super) payload: spec_fn(Json, bool) -> Json,
    pub(super) key: spec_fn(Json) -> N,
    pub(super) name: spec_fn(N) -> Option<Seq<u8>>,
    pub(super) raw: spec_fn(Json, N) -> Option<Entry>,
    pub(super) storage: spec_fn(Json) -> Json,
    pub(super) fields: spec_fn(Json) -> Json,
    pub(super) builtin: spec_fn(Json, N) -> Option<Json>,
    pub(super) link: spec_fn(Json) -> Option<Json>,
    pub(super) intrinsic: spec_fn(Json) -> Json,
    pub(super) height: spec_fn(Json) -> nat,
    pub(super) barrier: spec_fn(Json, N) -> bool,
    pub(super) description: spec_fn(Json) -> Json,
    pub(super) stack: spec_fn(Json, Entry) -> Json,
}

/// The guest invokes a getter with the original receiver, even when another
/// object supplied the descriptor. Payloads retain their graph identities.
pub(super) enum Completion {
    Nullish,
    Value(Json),
    Invoke(Json, Json),
}

impl<N> Heap<N> {
    pub(super) open spec fn live(self, v: Json) -> bool { !matches!((self.tag)(v), NULL|UNDEFINED|ABSENT) }

    pub(super) open spec fn stored(self, v: Json, n: N) -> Option<Entry> {
        match (self.raw)(v, n) { Some(e) if (self.tag)(e.slot) != ABSENT => Some(e), _ => None }
    }

    pub(super) closed spec fn own(self, v: Json, n: N) -> Option<Entry> {
        let t = (self.tag)(v);
        let key = (self.name)(n);
        let metadata = key == Some(b"name"@) || key == Some(b"length"@) || key == Some(b"prototype"@);
        let source = if t == OBJECT { v } else if t == FUNCTION && metadata { (self.fields)(v) } else { (self.storage)(v) };
        let e = self.stored(source, n);
        let deferred = (t == VIEW || t == ARRAY) && e.is_some() && !e.unwrap().is_accessor() && e.unwrap().attributes & NATIVE_FIELD != 0;
        if e.is_some() && !deferred { e } else {
            let attributes = if deferred { e.unwrap().attributes } else { ENUMERABLE };
            match (self.builtin)(v, n) { Some(slot) => Some(Entry { slot, attributes }), None => None }
        }
    }

    pub(super) open spec fn parent(self, v: Json) -> Json {
        if !self.live(v) { null_mut() }
        else { match (self.link)(v) { Some(p) => p, None => (self.intrinsic)(v) } }
    }

    pub(super) closed spec fn nearest(self, v: Json, n: N, inherited: bool) -> Option<(Json, Entry)>
        decreases (self.height)(v),
    {
        let p = self.parent(v);
        if !self.live(v) { None }
        else if let Some(e) = self.own(v, n) { Some((v, e)) }
        else if inherited && !(self.barrier)(v, n) && (self.height)(p) < (self.height)(v) {
            self.nearest(p, n, true)
        } else { None }
    }

    // Compare the dependencies of one lookup in two heap snapshots. A changed
    // link restarts at its new parent. An own property hides every later link.
    spec fn restart(self, next: Self, v: Json, n: N) -> Option<Json>
        decreases (self.height)(v),
    {
        if self.live(v) != next.live(v) || self.own(v, n) != next.own(v, n) { Some(v) }
        else if !self.live(v) || self.own(v, n).is_some() { None }
        else if (self.barrier)(v, n) != (next.barrier)(v, n) { Some(v) }
        else if (self.barrier)(v, n) { None }
        else if self.parent(v) != next.parent(v) { Some(next.parent(v)) }
        else if (self.height)(self.parent(v)) < (self.height)(v) {
            self.restart(next, self.parent(v), n)
        } else { None }
    }

    spec fn acyclic(self) -> bool {
        forall |v: Json| self.live(v) ==> (self.height)(#[trigger] self.parent(v)) < (self.height)(v)
    }

    // The snapshots can span arbitrarily many writes through any alias. Only
    // descriptor resolution is reusable. Payloads and accessors come from next.
    spec fn revised(self, next: Self, v: Json, n: N) -> Option<(Json, Entry)> {
        match self.restart(next, v, n) {
            Some(start) => next.nearest(start, n, true),
            None => self.nearest(v, n, true),
        }
    }

    pub(super) closed spec fn history(self, v: Json, n: N, found: Option<(Json, Entry)>) -> bool {
        self.acyclic() ==> forall |prior: Self| prior.acyclic() ==>
            found == #[trigger] prior.revised(self, v, n)
    }

    proof fn resolution(self, v: Json, n: N)
        ensures self.history(v, n, self.nearest(v, n, true)),
        decreases (self.height)(v),
    {
        assert forall |prior: Self| self.acyclic() && prior.acyclic() implies
            self.nearest(v, n, true) == #[trigger] prior.revised(self, v, n) by {
            if self.live(v) && self.own(v, n).is_none() && !(self.barrier)(v, n) {
                self.resolution(self.parent(v), n);
                assert(self.nearest(self.parent(v), n, true) == prior.revised(self, self.parent(v), n));
            }
        }
    }

    pub(super) open spec fn value(self, slot: Json) -> Json {
        let p = if (self.tag)(slot) == MEMBER { (self.payload)(slot, false) } else { slot };
        if matches!((self.tag)(p), ABSENT|UNDEFINED) { null_mut() } else { p }
    }

    pub(super) open spec fn accessor(self, pair: Json, write: bool) -> Json {
        if (self.tag)(pair) == MEMBER { self.value((self.payload)(pair, write)) } else { null_mut() }
    }

    pub(super) open spec fn data(self, e: Entry) -> Option<Json> {
        if e.is_accessor() { None } else { Some(self.value(e.slot)) }
    }

    // Private pairs never escape as data. Materialization of an error stack
    // and the symbol description produce language values as well.
    pub(super) open spec fn well_formed(self) -> bool {
        &&& (self.tag)(null_mut()) == UNDEFINED
        &&& forall |p: Json| (self.tag)(#[trigger] self.value(p)) != MEMBER
        &&& forall |v: Json| (self.tag)(#[trigger] (self.description)(v)) != MEMBER
        &&& forall |v: Json, e: Entry| (self.tag)(#[trigger] (self.stack)(v, e)) != MEMBER
    }

    pub(super) closed spec fn get(self, v: Json, n: N, receiver: Json, mode: Read) -> Completion {
        if !self.live(v) { Completion::Nullish }
        else if (self.tag)(v) == SYMBOL && (self.name)(n) == Some(b"description"@) {
            Completion::Value((self.description)(v))
        } else { match self.nearest(v, n, mode != Read::Own) {
            None => Completion::Value(null_mut()),
            Some((holder, e)) => {
                if e.stack() { Completion::Value((self.stack)(holder, e)) }
                else if !e.is_accessor() { Completion::Value(self.value(e.slot)) }
                else {
                    let f = self.accessor(e.slot, false);
                    if mode == Read::Resolve && f@.addr != 0 { Completion::Invoke(f, receiver) }
                    else { Completion::Value(null_mut()) }
                }
            }
        }
    } }

    pub(super) open spec fn fast(self, v: Json, key: Json, out: Json) -> bool {
        let n = (self.key)(key);
        let allowed = (self.tag)(v) == OBJECT && matches!((self.tag)(key), STRING|SYMBOL);
        let expected = match self.stored(v, n) { Some(e) if allowed => self.data(e), _ => None };
        &&& out == if let Some(value) = expected { value } else { null_mut() }
        &&& out@.addr != 0 ==> forall |receiver: Json|
            #[trigger] self.get(v, n, receiver, Read::Resolve) == Completion::Value(out)
    }
}
}
