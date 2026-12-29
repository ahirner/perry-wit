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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Layouts {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.valid(),out.size()==0))]
    fn default() -> Self {
        Self {
            parent: Vec::new(),
            environments: HashMap::new(),
        }
    }
}
impl Layouts {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires self.valid(),i<self.size(),
        ensures out.0==ty,Position::Cell(out.1)==self.class(Position::Cell(i))))]
    pub(super) fn key(&self, ty: TypeHandle, i: usize) -> (TypeHandle, usize) {
        (ty, self.root(i))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(i=>requires old(self).valid(),old(self).size()<usize::MAX,
        ensures old(self).allocated(*final(self),i)))]
    pub(super) fn allocate(&mut self) -> usize {
        let i = self.parent.len();
        self.parent.push(i);
        i
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.valid(),i<self.size(),
        ensures out==self.label(i),out<=i,self.head(out)))]
    pub(super) fn root(&self, i: usize) -> usize {
        let mut j = i;
        #[cfg_attr(verus_keep_ghost,verus_spec(invariant j<self.parent@.len(),j<=i,self.label(j)==self.label(i),decreases j))]
        while self.parent[j] != j {
            j = self.parent[j];
        }
        j
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires old(self).valid(),i<old(self).size(),
        ensures final(self).valid(),old(self).same(*final(self)),out==old(self).label(i),out<=i,final(self).head(out)))]
    pub(super) fn compress(&mut self, i: usize) -> usize {
        let mut current = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant
            self.valid(),old(self).same(*self),current<=i,self.label(current)==old(self).label(i),decreases current))]
        loop {
            let next = self.parent[current];
            let after = self.parent[next];
            if after == next {
                #[cfg(verus_keep_ghost)]
                proof_decl! {assert(self.label(next)==next);assert(self.label(current)==self.label(next));}
                return next;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {let ghost prev=*self;assert(self.label(next)==self.label(after));}
            self.parent[current] = after;
            #[cfg(verus_keep_ghost)]
            proof_decl! {prev.rewrite(*self,|x:usize|x);}
            current = after;
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(self).valid(),i<old(self).size(),old(self).knows(peer),
        ensures old(self).joined(*final(self),i,peer,out)))]
    pub(super) fn require(&mut self, i: usize, peer: Position) -> Option<(usize, usize)> {
        let j = match peer {
            Position::Cell(k) => k,
            Position::Environment(ty) => *self.environments.entry(ty).or_insert(i),
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! { old(self).rewrite(*self,|x:usize|x); }
        let a = self.compress(i);
        let b = self.compress(j);
        if a == b {
            return None;
        }
        let (root, retired) = if a < b { (a, b) } else { (b, a) };
        #[cfg(verus_keep_ghost)]
        proof_decl! {let ghost prev=*self;}
        self.parent[retired] = root;
        #[cfg(verus_keep_ghost)]
        proof_decl! {prev.rewrite(*self,|k:usize| if k==retired {root}else{k});}
        Some((root, retired))
    }
}
