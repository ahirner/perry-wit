// Select a single member on the fresh parsed tree, before allocating native storage.
use alloc::{collections::BTreeMap, vec::Vec};
use perry_rt_sys::{
    json::kind,
    layout::{
        descriptor::{Codec, UnionKey},
        numeric::IntegerToken,
    },
};

#[cfg(not(verus_keep_ghost))]
mod graph;

type Node = *mut u8;

/// Lexicographic order of the integer paths below the first differing key.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PathOrder {
    Equal,
    LeftPrefix,
    RightPrefix,
    LeftFirst,
    RightFirst,
}

impl PathOrder {
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec), verus_spec(out =>
        ensures forall |a:Seq<int>, b:Seq<int>, i:int, j:int, k:int|
            #[trigger] self.compares(a, i, b, j, k) && follows(a, i, b, j) && follows(b, j, a, i)
            && left == (i < a.len()) && right == (j < b.len()) && !(self is Equal)
            ==> out.compares(a, a.len() as int, b, b.len() as int, k), returns self.with_suffix(left,right)))]
    fn with_suffix(self, left: bool, right: bool) -> Self {
        match self {
            Self::LeftPrefix if left => Self::RightFirst,
            Self::RightPrefix if right => Self::LeftFirst,
            _ => self,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Edits(core::num::NonZeroUsize);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Edits {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.0@ == 1))]
    fn keep() -> Self {
        Self(core::num::NonZeroUsize::new(1).unwrap())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.0@ == 1))]
    fn empty(self) -> bool {
        self.0 == Self::keep().0
    }
}

#[derive(Clone, Copy)]
enum Change {
    Integer { bits: u64, signed: bool },
    Child(Edge),
}

#[derive(Clone, Copy)]
struct Edge {
    index: u32,
    key: Node,
    edits: Edits,
    previous: Edits,
}

#[derive(Default)]
struct Selector {
    changes: Vec<Change>,
    nested: BTreeMap<(u32, Node), Option<Edits>>,
}

#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Judgments;

trait Input: Judgments {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires built(old(selector).changes@),
        ensures final(self).choices() == old(self).choices(),
            final(self).tested() == old(self).tested().push(schema),
            old(self).choices().selects(schema, out),
            built(final(selector).changes@), old(selector).changes@.is_prefix_of(final(selector).changes@),
            out matches Some(e) ==> e.valid(final(selector).changes@)))]
    fn test(&mut self, selector: &mut Selector, schema: u32) -> Option<Edits>;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires a.addr()!=0,b.addr()!=0,
        ensures out == ((self.choices().name)(a) < (self.choices().name)(b))))]
    fn earlier(&self, a: Node, b: Node) -> bool;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.choices().tag == kind::NUMBER,
        ensures out == self.choices().token))]
    fn number(&self) -> IntegerToken;

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.choices().tag == kind::STRING, literal != 0,
        ensures out.0@ == self.choices().text, out.1@ == (self.choices().literal)(literal)))]
    fn strings(&self, literal: u32) -> (&[u8], &[u8]);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires input.choices().tag == kind::STRING,
    ensures out == input.choices().matches_literal(detail)))]
fn matches_text(input: &impl Input, detail: u32) -> bool {
    if detail == 0 {
        return true;
    }
    let (actual, literal) = input.strings(detail);
    actual == literal
}

impl Selector {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires built(old(self).changes@), old(self).changes.len()+2 <= usize::MAX, tag == input.choices().tag,
        ensures built(final(self).changes@), old(self).changes@.is_prefix_of(final(self).changes@),
            input.choices().scalar(kind, detail, final(self).changes@, out)))]
    fn scalar(&mut self, kind: u32, detail: u32, tag: u32, input: &impl Input) -> Option<Edits> {
        match (Codec::of(kind), tag, detail) {
            (Codec::Number, kind::NUMBER, _) | (Codec::Boolean, kind::BOOLEAN, _) => {}
            (Codec::String, kind::STRING, _) if matches_text(input, detail) => {}
            (codec @ (Codec::Signed | Codec::Unsigned), kind::NUMBER, 64) => {
                let signed = matches!(codec, Codec::Signed);
                let bits = input.number().bits(signed)?;
                return Some(self.add(Change::Integer { bits, signed }));
            }
            _ => return None,
        }
        Some(Edits::keep())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires built(old(self).changes@), old(reader).choices().tag == tag,
            old(reader).choices().classified(members@, UnionKey::Graph(tag).head()),
        ensures built(final(self).changes@), old(self).changes@.is_prefix_of(final(self).changes@),
            old(reader).choices().wins(members@, members@.len() as int, out, final(self).changes@),
            final(reader).tested().len() <= old(reader).tested().len() + members.len(),
            exists |n:int| 0 <= n <= members.len()
                && final(reader).tested() == old(reader).tested() + #[trigger] visits(members@, UnionKey::Graph(tag).head(), n)
                && (n == members.len() || (out matches Some(r) && r.0@ == 1))))]
    #[inline(always)]
    fn select(&mut self, tag: u32, members: &[[u32; 2]], reader: &mut impl Input) -> Option<Edits> {
        let key = UnionKey::Graph(tag);
        let mut i = 0;
        let mut best = None;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            built(self.changes@), old(self).changes@.is_prefix_of(self.changes@),
            best matches Some(b) ==> b.0@ > 1,
            i <= members.len(), reader.choices() == old(reader).choices(),
            reader.tested() == old(reader).tested() + visits(members@, key.head(), i as int),
            reader.tested().len() <= old(reader).tested().len() + i,
            old(reader).choices().wins(members@, i as int, best, self.changes@),
            decreases members.len() - i))]
        loop {
            let at = key.next_member(members, i);
            if at == members.len() {
                break;
            }
            let child = members[at][1];
            let answer = reader.test(self, child);
            #[cfg(verus_keep_ghost)]
            proof! { assert(reader.tested() =~= old(reader).tested() + visits(members@, key.head(), at + 1)); }
            if let Some(result) = answer {
                if result.empty() {
                    return Some(result);
                }
                if match best {
                    Some(prior) => matches!(
                        self.difference(result, prior, reader),
                        PathOrder::LeftFirst | PathOrder::LeftPrefix
                    ),
                    None => true,
                } {
                    best = Some(result);
                }
            }
            i = at + 1;
        }
        best
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires built(old(self).changes@), old(self).changes.len()+2 <= usize::MAX,
            links(old(self).changes@,old(self).changes.len() as int,change),
        ensures final(self).changes@ == old(self).changes@.push(change),
            built(final(self).changes@), out.0@ == old(self).changes.len()+2))]
    fn add(&mut self, change: Change) -> Edits {
        self.changes.push(change);
        Edits(core::num::NonZeroUsize::new(self.changes.len() + 1).unwrap())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires edits.valid(self.changes@), ensures out == edits.get(self.changes@)))]
    fn change(&self, edits: Edits) -> Option<Change> {
        Some(self.changes[edits.0.get().checked_sub(2)?])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires edits.valid(self.changes@), built(self.changes@),
        ensures out == edits.top(self.changes@),
            out matches Some(edge) ==> links(self.changes@,edits.0@-2,Change::Child(edge)) && edge.previous.at(self.changes@,edge.index) is None,
            forall |i:u32| #[trigger] edits.at(self.changes@,i) == match out {
                Some(e) if e.index == i => Some(e), Some(e) => e.previous.at(self.changes@,i), _ => None,
            }))]
    fn head(&self, edits: Edits) -> Option<Edge> {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(Edits::at,2); }
        match self.change(edits) {
            Some(Change::Child(edge)) => Some(edge),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns input.choices().order()(a) < input.choices().order()(b)))]
    fn before(a: Edge, b: Edge, input: &impl Input) -> bool {
        if a.key.addr() == 0 {
            b.key.addr() != 0 || a.index < b.index
        } else {
            b.key.addr() != 0 && input.earlier(a.key, b.key)
        }
    }

    /// Siblings are in input order. The first differing path decides unless
    /// the other list ended at the common prefix.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires built(self.changes@), x.valid(self.changes@), y.valid(self.changes@),
        ensures priority(self.changes@,input.choices().order(),x,y,out),
        decreases x.0@ + y.0@))]
    fn difference(&self, x: Edits, y: Edits, input: &impl Input) -> PathOrder {
        use PathOrder::*;
        let (mut a, mut b) = (x, y);
        if a.0 == b.0 {
            return Equal;
        }
        if a.empty() {
            return LeftPrefix;
        }
        if b.empty() {
            return RightPrefix;
        }
        let mut first: Option<Edge> = None;
        let mut last_a = None;
        let mut last_b = None;
        let mut result = Equal;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            a.valid(self.changes@), b.valid(self.changes@),
            a.0@ <= x.0@, b.0@ <= y.0@,
            furthest(self.changes@,input.choices().order(),x,a,last_a),
            furthest(self.changes@,input.choices().order(),y,b,last_b),
            earliest(self.changes@,input.choices().order(),x,y,a,b,first,result),
            decreases a.0@ + b.0@))]
        loop {
            let (left, right) = (self.head(a), self.head(b));
            let (edge, diff, left, right) = match (left, right) {
                (Some(l), Some(r)) if l.index == r.index => {
                    (l, self.difference(l.edits, r.edits, input), left, right)
                }
                (Some(l), r) if !matches!(r, Some(x) if x.index > l.index) => {
                    (l, RightPrefix, left, None)
                }
                (_, Some(r)) => (r, LeftPrefix, None, right),
                _ => break,
            };
            if let Some(l) = left {
                a = l.previous;
                if !matches!(last_a, Some(x) if !Self::before(x,l,input)) {
                    last_a = Some(l);
                }
            }
            if let Some(h) = right {
                b = h.previous;
                if !matches!(last_b, Some(x) if !Self::before(x,h,input)) {
                    last_b = Some(h);
                }
            }
            if !matches!(diff, Equal) && !matches!(first,Some(x) if !Self::before(edge,x,input)) {
                first = Some(edge);
                result = diff;
            }
        }
        let Some(key) = first else { return Equal };
        let out = result.with_suffix(
            matches!(last_a, Some(x) if Self::before(key,x,input)),
            matches!(last_b, Some(x) if Self::before(key,x,input)),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let t=self.changes@;
            let r=input.choices().order();
            assert(out == result.with_suffix(x.later(t,r,key),y.later(t,r,key)));
        }
        out
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires built(old(self).changes@), old(self).changes.len()+2 <= usize::MAX,
            previous.valid(old(self).changes@), edits.valid(old(self).changes@),
            previous.0@ > 1 ==> (previous.top(old(self).changes@) matches Some(p) && p.index < index),
        ensures built(final(self).changes@), out.valid(final(self).changes@),
            if edits.0@ == 1 {out == previous && final(self).changes@ == old(self).changes@}
            else {out.0@ == old(self).changes.len()+2 &&
                final(self).changes@ == old(self).changes@.push(Change::Child(Edge{index,key,edits,previous}))}))]
    fn extend(&mut self, previous: Edits, index: u32, key: Node, edits: Edits) -> Edits {
        if edits.empty() {
            return previous;
        }
        self.add(Change::Child(Edge {
            index,
            key,
            edits,
            previous,
        }))
    }
}
