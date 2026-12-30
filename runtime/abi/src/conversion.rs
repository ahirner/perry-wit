// Project one guest value onto a finite wire shape. Children are addressed
// in contract order, independently of the source's physical field order.
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Input;
#[cfg(not(verus_keep_ghost))]
use core::marker::Sized as Output;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(verus_keep_ghost, derive(StructuralEq))]
pub enum Scalar {
    Boolean,
    Number,
    Text,
    BigInt,
    Bytes,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Atom(Scalar),
    Record,
    Tuple,
    List,
    Variant,
    Unsupported,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Data {
    Missing,
    Undefined,
    Null,
    Atom(Scalar, u64),
    Object,
    Array(u32),
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Arm {
    pub index: u32,
    pub payload: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cell {
    None,
    Bits(u64),
    Record,
    Tuple,
    List,
    Case(Arm),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Reply {
    pub returned: bool,
    pub status: Option<bool>,
    pub value: bool,
    pub error: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Node {
    pub shape: Shape,
    pub reply: Option<Reply>,
    pub optional: bool,
    pub data: Data,
    pub width: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Key {
    Field(u32),
    Item(u32),
    Payload(u32),
    Returned,
    Success,
    Failure,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Invalid;

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>requires c.input().shaped(), c.input().node==self,
        ensures out.is_ok()==self.accepts(c.input().arm),out matches Ok(h) ==> self.reads(c.input().arm,h)))]
    fn checked(self, c: &impl Cursor) -> Result<Cell, Invalid> {
        if self.optional && matches!(self.data, Data::Null | Data::Undefined | Data::Missing) {
            return Ok(Cell::None);
        }
        if let Some(reply) = self.reply {
            let success = match reply.status {
                Some(ok) => ok,
                None if reply.returned => true,
                None => return Err(Invalid),
            };
            return Ok(Cell::Case(if success {
                Arm {
                    index: 1,
                    payload: reply.value,
                }
            } else {
                Arm {
                    index: 0,
                    payload: reply.error,
                }
            }));
        }
        Ok(match (self.shape, self.data) {
            (Shape::Atom(t), Data::Atom(k, bits)) if t == k => Cell::Bits(bits),
            (Shape::Record, Data::Object) => Cell::Record,
            (Shape::Tuple, Data::Array(n)) if self.width == n => Cell::Tuple,
            (Shape::List | Shape::Atom(Scalar::Bytes), Data::Array(_)) => Cell::List,
            (Shape::Variant, Data::Object) => {
                let name = c.label();
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant c.input().arm matches Some(a) ==> index<=a.index))]
                for index in 0..self.width {
                    if let Some(payload) = c.case(name, index) {
                        return Ok(Cell::Case(Arm { index, payload }));
                    }
                }
                return Err(Invalid);
            }
            _ => return Err(Invalid),
        })
    }
}

/// A cursor pairs a source observation with a destination descriptor.
pub trait Cursor: Input + Sized {
    type Built: Output;
    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.input().node))]
    fn inspect(&self) -> Node;
    #[cfg_attr(verus_keep_ghost,verus_spec(requires self.input().node.shape is Variant,
        self.input().node.data is Object,returns self.input().label))]
    fn label(&self) -> u32;
    #[cfg_attr(verus_keep_ghost,verus_spec(requires name==self.input().label,self.input().node.shape is Variant,
        i<self.input().node.width,returns match self.input().arm {Some(a) if i==a.index=>Some(a.payload),_=>None}))]
    fn case(&self, name: u32, i: u32) -> Option<bool>;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.input().key(key.position(),key), ensures out.input()==self.input().children[key.position() as int]))]
    fn child(&self, key: Key) -> Self;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires len==self.input().children.len(), ensures out.output()==(Tree{head:h,children:Seq::empty()})))]
    fn start(&self, h: Cell, len: u32) -> Self::Built;
    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(dst).output().children.len()==i,
        ensures final(dst).output()==old(dst).output().push(value.output())))]
    fn store(&self, dst: &mut Self::Built, i: u32, value: Self::Built);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires c.input().shaped(),
    ensures c.input().preserved(out),decreases c.input()))]
pub fn convert<C: Cursor>(c: &C) -> Result<C::Built, Invalid> {
    let n = c.inspect();
    let h = n.checked(c)?;
    let len = match h {
        Cell::List => match n.data {
            Data::Array(len) => len,
            _ => return Err(Invalid),
        },
        Cell::None | Cell::Bits(_) => 0,
        Cell::Case(a) => {
            if a.payload {
                1
            } else {
                0
            }
        }
        Cell::Record | Cell::Tuple => n.width,
    };
    let mut dst = c.start(h, len);
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant len==c.input().children.len(),
        c.input().prefix(dst.output(),i as int)))]
    for i in 0..len {
        let key = match h {
            Cell::Record => Key::Field(i),
            Cell::Case(a) => match n.reply {
                Some(reply) => match reply.status {
                    None => Key::Returned,
                    Some(true) => Key::Success,
                    Some(false) => Key::Failure,
                },
                None => Key::Payload(a.index),
            },
            Cell::List | Cell::Tuple => Key::Item(i),
            _ => return Err(Invalid),
        };
        let source = c.child(key);
        let value = convert(&source)?;
        c.store(&mut dst, i, value);
    }
    Ok(dst)
}
