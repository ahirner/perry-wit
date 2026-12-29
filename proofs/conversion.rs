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
    pub open spec fn accepts(self,arm:Option<Arm>)->bool {
        if self.absent() {self.optional} else {match self.shape {
            Shape::Atom(k)=>match self.data {Data::Atom(t,_) => k==t,_=>false},
            Shape::Record=>self.data==Data::Object,
            Shape::List|Shape::Tuple=>self.data==Data::Array(self.width),
            Shape::Variant=>self.data==Data::Object && arm.is_some(),
            Shape::Unsupported=>false,
        }}
    }
    pub open spec fn reads(self,arm:Option<Arm>,h:Cell)->bool {
        match h {
            Cell::None=>self.absent() && self.optional,
            Cell::Bits(x)=>match self.shape {Shape::Atom(k)=>self.data==Data::Atom(k,x),_=>false},
            Cell::Record=>self.data==Data::Object && self.shape is Record,
            Cell::Tuple=>self.shape is Tuple && self.data==Data::Array(self.width),
            Cell::List=>self.shape is List && self.data==Data::Array(self.width),
            Cell::Case(a)=>self.data==Data::Object && self.shape is Variant && arm==Some(a),
        }
    }
}
impl Key {
    pub open spec fn position(self)->u32 {
        match self { Key::Field(i) | Key::Item(i)=>i, Key::Payload(_)=>0 }
    }
}
impl Source {
    pub open spec fn shaped(self)->bool decreases self {
        let n=self.node;
        &&& self.arm matches Some(a) ==> n.shape is Variant && n.data is Object && a.index<n.width
        &&& n.accepts(self.arm) ==> self.children.len()==if n.absent() || n.shape is Atom {0}
            else if n.shape is Variant {if self.arm.unwrap().payload {1} else {0}} else {n.width as int}
        &&& forall |i:int| 0<=i<self.children.len() ==> (#[trigger] self.children[i]).shaped()
    }
    pub open spec fn key(self,i:u32,k:Key)->bool {
        i<self.children.len() && match self.node.shape {
            Shape::Record=>k==Key::Field(i),
            Shape::Tuple|Shape::List=>k==Key::Item(i),
            Shape::Variant=>match self.arm {Some(a)=>k==Key::Payload(a.index),_=>false},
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
