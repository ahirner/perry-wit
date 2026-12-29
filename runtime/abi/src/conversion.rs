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
pub struct Node {
    pub shape: Shape,
    pub optional: bool,
    pub data: Data,
    pub arm: Option<Arm>,
    pub width: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Key {
    Field(u32),
    Item(u32),
    Payload(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Invalid;

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures out.is_ok()==self.accepts(),out matches Ok(h) ==> self.reads(h)))]
    fn checked(self) -> Result<Cell, Invalid> {
        Ok(match (self.shape, self.data) {
            (_, Data::Null | Data::Undefined | Data::Missing) => {
                if self.optional {
                    Cell::None
                } else {
                    return Err(Invalid);
                }
            }
            (Shape::Atom(t), Data::Atom(k, bits)) if t == k => Cell::Bits(bits),
            (Shape::Record, Data::Object) => Cell::Record,
            (Shape::Tuple, Data::Array(n)) if self.width == n => Cell::Tuple,
            (Shape::List, Data::Array(n)) if self.width == n => Cell::List,
            (Shape::Variant, Data::Object) => Cell::Case(match self.arm {
                Some(a) => a,
                None => return Err(Invalid),
            }),
            _ => return Err(Invalid),
        })
    }
}

/// A cursor pairs a source observation with a destination descriptor.
pub trait Cursor: Input + Sized {
    type Built: Output;
    #[cfg_attr(verus_keep_ghost,verus_spec(returns self.input().node))]
    fn inspect(&self) -> Node;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.input().key(i,key), ensures out.input()==self.input().children[i as int]))]
    fn child(&self, i: u32, key: Key) -> Self;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.output()==(Tree{head:h,children:Seq::empty()})))]
    fn start(&self, h: Cell) -> Self::Built;
    #[cfg_attr(verus_keep_ghost,verus_spec(requires old(dst).output().children.len()==i,
        ensures final(dst).output()==old(dst).output().push(value.output())))]
    fn store(&self, dst: &mut Self::Built, i: u32, value: Self::Built);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires c.input().shaped(),
    ensures c.input().preserved(out),decreases c.input()))]
pub fn convert<C: Cursor>(c: &C) -> Result<C::Built, Invalid> {
    let n = c.inspect();
    let h = n.checked()?;
    let mut dst = c.start(h);
    let len = match h {
        Cell::None | Cell::Bits(_) => 0,
        Cell::Case(a) => {
            if a.payload {
                1
            } else {
                0
            }
        }
        _ => n.width,
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(invariant len==c.input().children.len(),
        c.input().prefix(dst.output(),i as int)))]
    for i in 0..len {
        let key = match h {
            Cell::Record => Key::Field(i),
            Cell::Case(a) => Key::Payload(a.index),
            Cell::List | Cell::Tuple => Key::Item(i),
            _ => return Err(Invalid),
        };
        let source = c.child(i, key);
        let value = convert(&source)?;
        c.store(&mut dst, i, value);
    }
    Ok(dst)
}
