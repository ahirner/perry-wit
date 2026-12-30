use perry_mir::capture::Mode;
verus! {
type Address=(int,Register,nat);
type Heap=IMap<Address,Option<int>>;

impl Branch {
    pub(super) closed spec fn renews(self,c:Capture,out:Option<(Register,&[Field])>)->bool {
        let changes=match self {
            Branch::Loop(Some(k)) | Branch::Advance(Some(k))=>c.scope==Scope::Iteration(k),
            _=>false,
        };
        &&& out.is_some()==changes
        &&& out matches Some((r,parts)) ==> {
            &&& r==c.slot
            &&& parts@==if c.mode==Mode::Snapshot {seq![]} else if c.reservation.is_some(){
                seq![Field::Initialized,Field::Value]
            } else {seq![Field::Value]}
            &&& forall |h:Heap,owner:int,g:nat| #[trigger] h.dom().contains((owner,c.slot,g)) ==> {
                let old=(owner,c.slot,g);
                let next=(owner,r,g+1);
                let saved=if parts@.contains(Field::Initialized) {h[old]}else{Some(h[old].unwrap())};
                let after=h.insert(next,saved);
                !h.dom().contains(next) && (h[old].is_some() || (c.mode !is Snapshot && c.reservation.is_some())) ==> {
                    &&& after[next]==h[old]
                    &&& forall |v:Option<int>| {
                        let written=#[trigger] h.insert(next,v);
                        written=~=after.insert(next,v) && written.remove(next)=~=h
                    }
                }
            }
        }
    }
}
}
