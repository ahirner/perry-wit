verus! {
pub trait Input: Sized { spec fn src(self) -> Source; }
pub trait Output: Sized { spec fn tree(self) -> Tree; }
pub struct Source { pub node: Node, pub label: u32, pub arm: Option<Arm>, pub items: Seq<Source> }
pub struct Tree { pub cell: Cell, pub items: Seq<Tree> }

impl Source {
    pub open spec fn head(self) -> Option<Cell> {
        let n=self.node;
        if n.optional && (n.data is Missing || n.data is Null || n.data is Undefined) { Some(Cell::None) } else {
        match n.shape {
            Shape::List if n.data is Array => Some(Cell::List),
            Shape::Atom(Scalar::Bytes) if n.data is Array => Some(Cell::List),
            Shape::Atom(t) => match n.data { Data::Atom(u,x) if t==u=>Some(Cell::Bits(x)), _=>None },
            Shape::Record if n.data is Object => Some(Cell::Record),
            Shape::Tuple if n.data==Data::Array(n.width) => Some(Cell::Tuple),
            Shape::Variant => match n.reply {
                Some(r) if r.status==Some(false) => Some(Cell::Case(Arm{index:0,payload:r.error})),
                Some(r) if r.status==Some(true) || r.returned => Some(Cell::Case(Arm{index:1,payload:r.value})),
                None => match self.arm {Some(a)=>Some(Cell::Case(a)), None=>None},
                _ => None,
            },
            _ => None,
        }}
    }

    pub open spec fn shaped(self)->bool decreases self {
        let n=self.node;
        &&& n.reply.is_some() ==> n.shape is Variant && n.width==2
        &&& self.arm matches Some(a) ==> n.shape is Variant && a.index<n.width && n.data is Object
        &&& self.head() matches Some(h) ==> self.items.len()==match h {
            Cell::Record | Cell::Tuple => n.width as int,
            Cell::List => if let Data::Array(m)=n.data {m as int} else {0},
            Cell::Case(a) if a.payload => 1,
            _ => 0,
        }
        &&& forall |i:int| 0<=i<self.items.len() ==> {
            let item=#[trigger] self.items[i];
            item.shaped() && (n.shape==Shape::Atom(Scalar::Bytes) ==>
                item.node.shape==Shape::Atom(Scalar::Number) && !item.node.optional)
        }
    }

    pub open spec fn locates(self,k:Key,i:int)->bool {
        0<=i<self.items.len() && match self.node.shape {
            Shape::Record => k==Key::Field(i as u32),
            Shape::Variant => match self.node.reply {
                Some(r)=>match r.status { Some(false)=>k is Failure, Some(true)=>k is Success, None=>k is Returned },
                None=>self.arm matches Some(a) && k==Key::Payload(a.index),
            },
            _=>k==Key::Item(i as u32),
        }
    }

    pub open spec fn valid(self)->bool decreases self {
        self.head().is_some() && forall |i:int| 0<=i<self.items.len() ==> (#[trigger] self.items[i]).valid()
    }

    pub open spec fn reads(self,t:Tree,n:int)->bool decreases self {
        &&& self.head()==Some(t.cell)
        &&& t.items.len()==n<=self.items.len()
        &&& forall |i:int| 0<=i<n ==> {
            let item=#[trigger] self.items[i];
            item.valid() && item.reads(t.items[i],item.items.len() as int)
        }
    }

    pub open spec fn delivered<T:Output>(self,r:Result<T,Invalid>)->bool {
        r.is_ok()==self.valid() && (r matches Ok(v) ==> self.reads(v.tree(),self.items.len() as int))
    }
}
impl Key {
    pub open spec fn index(self)->int { match self {Key::Field(i) | Key::Item(i)=>i as int,_=>0} }
}
}
