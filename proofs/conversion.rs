verus! {
pub trait Input: Sized { spec fn input(&self)->Source; }
pub trait Output: Sized { spec fn output(&self)->Tree; }
pub struct Source { pub node:Node,pub label:u32,pub arm:Option<Arm>,pub children:Seq<Source> }
pub struct Tree { pub head:Cell,pub children:Seq<Tree> }
impl Tree {
    pub open spec fn push(self,x:Tree)->Tree { Tree{children:self.children.push(x),..self} }
}
impl Node {
    pub open spec fn absent(self)->bool { self.data==Data::Missing || self.data==Data::Null || self.data==Data::Undefined }
    pub open spec fn selected(self,arm:Option<Arm>)->Option<Arm> {
        if self.optional && self.absent() {None} else {match self.reply {
            Some(r)=>match r.status {
                Some(false)=>Some(Arm{index:0,payload:r.error}),
                Some(true)=>Some(Arm{index:1,payload:r.value}),
                None if r.returned=>Some(Arm{index:1,payload:r.value}),
                None=>None,
            },
            None=>if self.data is Object {arm} else {None},
        }}
    }
    pub open spec fn observe(self,arm:Option<Arm>)->Option<Cell> {
        if self.optional && self.absent() {Some(Cell::None)} else {match self.shape {
            Shape::List if self.data is Array=>Some(Cell::List),
            Shape::Atom(Scalar::Bytes) if self.data is Array=>Some(Cell::List),
            Shape::Atom(k)=>match self.data {Data::Atom(t,x) if t==k=>Some(Cell::Bits(x)),_=>None},
            Shape::Record if self.data==Data::Object=>Some(Cell::Record),
            Shape::Tuple if self.data==Data::Array(self.width)=>Some(Cell::Tuple),
            Shape::Variant=>match self.selected(arm) {Some(a)=>Some(Cell::Case(a)),None=>None},
            _=>None,
        }}
    }
    pub open spec fn accepts(self,arm:Option<Arm>)->bool { self.observe(arm).is_some() }
    pub open spec fn reads(self,arm:Option<Arm>,h:Cell)->bool { self.observe(arm)==Some(h) }
}
impl Key {
    pub open spec fn position(self)->u32 {
        match self { Key::Field(i) | Key::Item(i)=>i, _=>0 }
    }
}
impl Source {
    pub open spec fn shaped(self)->bool decreases self {
        let n=self.node;
        &&& self.arm matches Some(a) ==> n.shape is Variant && n.data is Object && a.index<n.width
        &&& n.reply.is_some() ==> n.shape is Variant && n.width==2
        &&& n.accepts(self.arm) ==> self.children.len()==if n.shape is Variant {
            if n.selected(self.arm) matches Some(a) && a.payload {1} else {0}
        } else if n.absent() {0}
          else if let Data::Array(size)=n.data {size as int}
          else if n.shape is Atom {0} else {n.width as int}
        &&& n.shape==Shape::Atom(Scalar::Bytes) && n.data is Array ==>
            forall |i:int| 0<=i<self.children.len() ==> {
                let item=(#[trigger] self.children[i]).node;
                item.shape==Shape::Atom(Scalar::Number) && !item.optional
            }
        &&& forall |i:int| 0<=i<self.children.len() ==> (#[trigger] self.children[i]).shaped()
    }
    pub open spec fn key(self,i:u32,k:Key)->bool {
        i<self.children.len() && match self.node.shape {
            Shape::Record=>k==Key::Field(i),
            Shape::Tuple|Shape::List|Shape::Atom(Scalar::Bytes)=>k==Key::Item(i),
            Shape::Variant=>match self.node.reply {
                Some(r)=>match r.status { Some(true)=>k is Success,Some(false)=>k is Failure,None=>k is Returned },
                None=>self.arm matches Some(a) && k==Key::Payload(a.index),
            },
            _=>false,
        }
    }
    pub open spec fn valid(self)->bool decreases self {
        self.node.accepts(self.arm) && forall |i:int| 0<=i<self.children.len() ==> (#[trigger] self.children[i]).valid()
    }
    pub open spec fn reads(self,t:Tree)->bool decreases self {
        self.node.reads(self.arm,t.head) && t.children.len()==self.children.len() &&
            forall |i:int| 0<=i<self.children.len() ==> #[trigger] self.children[i].reads(t.children[i])
    }
    pub open spec fn prefix(self,t:Tree,n:int)->bool {
        &&& self.node.accepts(self.arm) && self.node.reads(self.arm,t.head) && t.children.len()==n
        &&& forall |i:int| 0<=i<n ==> (#[trigger] self.children[i]).valid() && self.children[i].reads(t.children[i])
    }
    pub open spec fn preserved<O:Output>(self,r:Result<O,Invalid>)->bool {
        match r { Ok(v)=>self.valid() && self.reads(v.output()), Err(Invalid)=>!self.valid() }
    }
}
}
