verus! {
spec fn announced(a:Address,source:OriginId,k:Key,n:int)->bool {
    a.0==source && match a.1 {Inventory::Own=>n>0,Inventory::Accessors=>n>1 && k.0!=Part::Data}
}

impl<S:Keys> Inventories<S> {
    pub(super) closed spec fn published<L:Readers,C:Cache,B:Marks>(self,z:Self,r:Subscriptions<L,C>,s:Subscriptions<L,C>,
        p:Pending<B>,q:Pending<B>,source:OriginId,k:Key,n:int)->bool{
        let a=self.problem@;
        let b=z.problem@;
        &&& z.established() && a.base.len()==b.base.len()
        &&& b.extends(a) && z@.index==self@.index && z.connected@==self.connected@
        &&& z.offers@<=self.offers@+n && z.high@>=self.high@
        &&& wave(self@,r,p).wakes(wave(z@,s,q))
        &&& forall|i:int|0<=i<a.base.len() ==> {
            let item=#[trigger] a.base[i];
            b.base[i]==if announced(item.address,source,k,n) {Premise{keys:item.keys.insert(k),..item}}else{item}
        }
    }

    proof fn unpublished<L:Readers,C:Cache,B:Marks>(self,r:Subscriptions<L,C>,p:Pending<B>,source:OriginId,k:Key)
        requires self.established(),r.ready(),p.ready(),
        ensures self.published(self,r,r,p,p,source,k,0),
    {
        assert(p.notices().skip(p.notices().len() as int) =~= seq![]);
        assert(Seq::<Reader>::empty().to_set() =~= Set::empty());
        assert(p.live().to_set().union(Set::empty()) =~= p.live().to_set());
    }

    proof fn published_next<L:Readers,C:Cache,B:Marks>(self,r:Subscriptions<L,C>,p:Pending<B>,a:Self,x:Subscriptions<L,C>,u:Pending<B>,
        b:Self,y:Subscriptions<L,C>,v:Pending<B>,source:OriginId,k:Key,kind:Inventory,n:int)
        requires self.published(a,r,x,p,u,source,k,n),0<=n<2,kind==if n==0{Inventory::Own}else{Inventory::Accessors},
            if let Some(id)=find(a@.index,(source,kind)) {
                if kind==Inventory::Own || k.0!=Part::Data {
                    a.propagated(b,x,y,u,v,id,Input::Descriptor(k))
                }else{a==b && x==y && u==v}
            }else{a==b && x==y && u==v},
        ensures self.published(b,r,y,p,v,source,k,n+1),
    {
        let start=wave(self@,r,p);
        let before=wave(a@,x,u);
        let end=wave(b@,y,v);
        if a!=b || x!=y || u!=v {start.consecutive(before,end);}
        let orig=self.problem@;
        if a!=b {chain(orig,a.problem@,b.problem@);}
        assert forall|i:int|0<=i<orig.base.len() implies {
            let item=#[trigger] orig.base[i];
            b.problem@.base[i]==if announced(item.address,source,k,n+1) {Premise{keys:item.keys.insert(k),..item}}else{item}
        } by {
            assert(a.problem@.represents(i,a@.rows[i]));
        }
    }
}
}
