use super::{
    HashMap, Idx,
    log::Log,
    member::{Access, Port},
    property::{Property, Selector},
};

/// Offsets in one insertion log. Each port has a list for all names,
/// a list for computed keys and one list per fixed name.
pub(super) struct AccessLog {
    entries: Log<Access>,
    positions: HashMap<u64, Vec<usize>>,
}

const COMPUTED: u64 = 2;
const NAMED: u64 = 4;

impl Access {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.lane()))]
    fn direction(self) -> u64 {
        match self.port {
            Port::Read(_) => 0,
            Port::Write(_) => 1,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == self.start()))]
    fn key_offset(self) -> u64 {
        let key = match self.property {
            Selector::Member(_, key)
            | Selector::Own(_, key)
            | Selector::Has(key)
            | Selector::Absent(key)
            | Selector::Reconfigured(key) => key,
            _ => return COMPUTED,
        };
        match key.bucket() {
            Some(id) => NAMED + 2 * id.index() as u64,
            None => COMPUTED,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => requires hash_map_inv(m),ensures out@ == offsets(m@,k)))]
fn lookup(m: &HashMap<u64, Vec<usize>>, k: u64) -> &[usize] {
    match m.get(&k) {
        Some(v) => v.as_slice(),
        None => &[],
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires hash_map_inv(old(m)),ensures hash_map_inv(final(m)),appended(old(m)@,final(m)@,k,i)))]
fn append(m: &mut HashMap<u64, Vec<usize>>, k: u64, i: usize) {
    m.entry(k).or_insert(Vec::new()).push(i);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AccessLog {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.valid(),out@ == Seq::<Access>::empty(),out.reads() == 0,out.probes()==0,out.matches()==0))]
    pub(super) fn empty() -> Self {
        Self {
            entries: Log::default(),
            positions: HashMap::default(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(fresh =>
        requires old(self).valid(),
        ensures old(self).recorded(*final(self),a,fresh,final(out)@),
    ))]
    pub(super) fn record(&mut self, a: Access, out: &mut Vec<Access>) -> bool {
        out.clear();
        let n = self.entries.len();
        if !self.entries.insert(a) {
            return false;
        }
        let side = a.direction();
        let start = a.key_offset();
        let other = 1 - side;
        let (x, y) = if start == COMPUTED {
            (lookup(&self.positions, other), &[] as &[usize])
        } else {
            (
                lookup(&self.positions, start + other),
                lookup(&self.positions, COMPUTED + other),
            )
        };
        proof_decl! {
            let ghost p=old(self)@;
            if start==2 { assert(y@ =~=Seq::<usize>::empty()); }
            old(self).select(a,x@,y@);
            assert(p.take(0) =~=Seq::<Access>::empty());
            reveal(Seq::filter);
        }
        let (mut i, mut j) = (0, 0);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant progress(p,a,x@,y@,i as int,j as int,out@),
                self.entries@.items == p.push(a),self.entries@.offers==old(self).entries@.offers+1,
                self.entries@.reads == old(self).entries@.reads + out@.len(),
            decreases x.len()-i + (y.len()-j),
        ))]
        while i < x.len() || j < y.len() {
            proof_decl! { let ghost u=i as int; let ghost v=j as int; }
            let at = if j == y.len() || (i < x.len() && x[i] < y[j]) {
                let k = x[i];
                i += 1;
                k
            } else {
                let k = y[j];
                j += 1;
                k
            };
            proof_decl! { advance(p,a,x@,y@,u,v,out@,at); }
            out.push(self.entries.read(at));
        }
        proof_decl! { finish(p,a,x@,y@,out@); }
        append(&mut self.positions, side, n);
        proof_decl! { let ghost mid=self.positions@; }
        append(&mut self.positions, start + side, n);
        proof_decl! { old(self).update(*self,a,mid);assert(self@.drop_last() =~= p); }
        true
    }
}

#[cfg(test)]
impl AccessLog {
    pub(super) fn iter(&self) -> impl Iterator<Item = Access> {
        self.entries.iter()
    }
}
