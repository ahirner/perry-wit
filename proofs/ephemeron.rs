verus! {
use crate::rows::hashed;
use links::{is_live, kept, leads};
broadcast use { links::stored, links::masked, links::grows };
spec fn doubled(n: int) -> bool decreases n { n == 8 || n > 8 && n % 2 == 0 && doubled(n / 2) }
/// Twice as many rows fit as live, and there are at most four per live row.
pub closed spec fn roomy(live: int, capacity: int) -> bool { doubled(capacity) && 2 * live <= capacity && (capacity == 8 || capacity < 4 * live) }
pub open spec fn key<const N: usize>(row: [Entry; N]) -> usize { row@[N - 1].key@.addr }
pub open spec fn is_vacant<const N: usize>(row: [Entry; N]) -> bool { forall |i: int| 0 <= i < N ==> (#[trigger] row@[i]).key@.addr == 0 && row@[i].value@.addr == 0 }
/// The rows that a search from `link` reads.
pub open spec fn depth(older: Seq<u32>, link: u32) -> nat decreases link {
    if 0 < link <= older.len() && older[link - 1] < link { 1 + depth(older, older[link - 1]) } else { 0 }
}
impl<const N: usize> Table<N> {
    pub open spec fn size(self) -> int { self.rows().len() as int }
    pub open spec fn rows(self) -> Seq<[Entry; N]> { self.rows@.items }
    pub open spec fn first(self, key: usize) -> u32 { self.newest@.items[(hashed(key) & ((self.size() - 1) as usize)) as int] }
    pub open spec fn depth(self, link: u32) -> nat { depth(self.older@.items, link) }
    pub open spec fn same(self, z: Self) -> bool { z.newest@.items == self.newest@.items && z.older@.items == self.older@.items && z.size() == self.size() }
    /// Only the first `used` rows are in use, and the bucket of its key leads to each.
    pub open spec fn filled(self, used: int) -> bool {
        let n = self.size();
        &&& 0 < N && 0 <= used <= n && 0 < n <= u32::MAX && self.newest@.items.len() == n && self.older@.items.len() == n
        &&& forall |b: int| 0 <= b < n ==> #[trigger] self.newest@.items[b] <= used
        &&& forall |i: int| 0 <= i < n ==> #[trigger] self.older@.items[i] <= i
        &&& forall |i: int| 0 <= i < n ==> key(#[trigger] self.rows()[i]) == 0 || i < used && leads(self.older@.items, self.first(key(self.rows()[i])), i)
        &&& forall |i: int| used <= i < n ==> !is_live(#[trigger] self.rows()[i])
    }
    pub open spec fn searched(self, z: Self, wanted: *mut u8, from: u32, link: u32, found: Option<(usize, [Entry; N])>) -> bool {
        &&& self.same(z) && z.rows() == self.rows() && link <= from
        &&& crate::work() ==> z.rows@.reads + self.depth(link) == self.rows@.reads + self.depth(from)
        &&& found matches Some((at, row)) ==> link < from && at < self.size() && row == self.rows()[at as int] && key(row) == wanted@.addr
        &&& forall |i: int| 0 <= i < self.size() && key(#[trigger] self.rows()[i]) == wanted@.addr && leads(self.older@.items, from, i) ==> (found matches Some((at, _)) && at == i) || leads(self.older@.items, link, i)
    }
}
impl Table<3> {
    pub open spec fn matching(self, registry: *mut u8, token: *mut u8, i: int) -> bool { 0 <= i < self.size() && self.rows()[i]@[0].key@.addr == registry@.addr && key(self.rows()[i]) == token@.addr }
    /// Only matching rows are gone, except for those that `link` still leads to.
    pub open spec fn canceling(self, z: Self, registry: *mut u8, token: *mut u8, link: u32) -> bool {
        &&& self.same(z) && link <= self.size()
        &&& crate::work() ==> z.rows@.reads + self.depth(link) == self.rows@.reads + self.depth(self.first(token@.addr))
        &&& forall |i: int| 0 <= i < self.size() ==> #[trigger] z.rows()[i] == self.rows()[i] || self.matching(registry, token, i) && is_vacant(z.rows()[i])
        &&& forall |i: int| self.matching(registry, token, i) ==> is_vacant(#[trigger] z.rows()[i]) || leads(self.older@.items, link, i)
    }
    pub open spec fn revoked(self, z: Self, registry: *mut u8, token: *mut u8) -> bool { exists |i: int| #![trigger self.rows()[i]] self.matching(registry, token, i) && is_vacant(z.rows()[i]) }
    /// The target is gone although the registry is not.
    pub open spec fn due(self, i: int) -> bool { is_live(self.rows()[i]) && self.rows()[i]@[1].key@.addr == 0 }
    pub open spec fn passes(self, z: Self, from: int, rest: int) -> bool {
        &&& self.same(z) && z.rows() == self.rows()
        &&& 0 <= rest <= from && forall |i: int| rest <= i < from ==> !#[trigger] self.due(i)
    }
    pub open spec fn takes(self, z: Self, from: int, rest: int, holding: Option<Entry>) -> bool {
        match holding {
            None => rest == 0 && self.passes(z, from, 0),
            Some(holding) => {
                let row = z.rows()[rest];
                &&& self.same(z) && 0 <= rest < from && self.due(rest) && holding == self.rows()[rest]@[0]
                &&& is_vacant(row) && z.rows() =~= self.rows().update(rest, row) && forall |i: int| rest < i < from ==> !#[trigger] self.due(i)
            },
        }
    }
}
mod links {
use super::*;
/// `link` leads to `row`.
pub open spec fn leads(older: Seq<u32>, link: u32, row: int) -> bool decreases link {
    0 < link <= older.len() && (link - 1 == row || older[link - 1] < link && leads(older, older[link - 1], row))
}
pub(super) broadcast proof fn stored(older: Seq<u32>, row: int, x: u32, link: u32, i: int)
    requires link <= row + 1 <= older.len(), x <= row,
    ensures #[trigger] leads(older.update(row, x), link, i) == if link == row + 1 { i == row || leads(older, x, i) } else { leads(older, link, i) },
    decreases link,
{
    if link == row + 1 { stored(older, row, x, x, i); }
    else if link > 0 && older[link - 1] < link { stored(older, row, x, older[link - 1], i); }
}
pub open spec fn is_live<const N: usize>(row: [Entry; N]) -> bool { row@[0].key@.addr != 0 }
/// The live rows among the first `n`.
pub open spec fn kept<const N: usize>(rows: Seq<[Entry; N]>, n: int) -> Seq<[Entry; N]> decreases n {
    if n <= 0 { Seq::empty() } else if is_live(rows[n - 1]) { kept(rows, n - 1).push(rows[n - 1]) } else { kept(rows, n - 1) }
}
/// More rows keep at least as many, and only live ones add to them.
pub(super) broadcast proof fn grows<const N: usize>(rows: Seq<[Entry; N]>, i: int, n: int)
    requires 0 <= i <= n,
    ensures #![trigger kept(rows, i), kept(rows, n)] kept(rows, i).len() + (if i < n && is_live(rows[i]) { 1nat } else { 0 }) <= kept(rows, n).len(), (forall |j: int| i <= j < n ==> !is_live(#[trigger] rows[j])) ==> kept(rows, i) == kept(rows, n),
    decreases n,
{ if i < n { grows(rows, i, n - 1); } }
pub(super) broadcast proof fn masked(h: usize, m: usize) ensures #[trigger] (h & m) <= m { assert(h & m <= m) by (bit_vector); }
}
}
