super::verus! {

pub struct Hir {
    pub symbol: usize,
    pub params: Vec<Def>,
    pub body: Vec<HirOp>,
}

pub enum HirOp {
    Use(usize),
    Literal(Literal),
    Object(Vec<usize>),
    Get(usize),
    Operate(Operator),
    Then,
    Else,
    Conditional,
    Bind(usize),
    Unsupported,
}

#[derive(Clone, Copy)]
pub enum Scalar {
    Bit,
    Opaque,
}

#[derive(Clone, Copy)]
pub enum Literal {
    Bit(bool),
    // The bits of an IEEE 754 double.
    Number(u64),
    Named(usize),
}

#[derive(Clone, Copy)]
pub enum Relation {
    Equal,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

// An operation takes one record that holds its operands by position.
#[derive(Clone, Copy)]
pub enum Operator {
    Compare(Relation),
    Truthy,
    Named(usize, Scalar),
}

#[derive(Clone, Copy)]
pub enum Sort {
    Bit,
    Opaque,
    Record(usize),
    Unsupported,
}

#[derive(Clone, Copy)]
pub struct Slot {
    pub name: usize,
    pub ty: Sort,
}

#[derive(Clone, Copy)]
pub struct Def {
    pub id: usize,
    pub ty: Sort,
}

// The host passes the arguments of an export by position.
#[derive(Clone, Copy)]
pub enum Linkage {
    Export,
    Internal,
}

pub struct Mir {
    pub symbol: usize,
    pub linkage: Linkage,
    // The source parameter that each argument holds.
    pub parameters: Vec<usize>,
    pub inputs: Vec<Sort>,
    pub output: Sort,
    pub entry: usize,
    pub args: Vec<Def>,
    pub layouts: Vec<Vec<Slot>>,
    pub body: Vec<MirOp>,
}

pub enum MirOp {
    Block(usize, Vec<Def>),
    Constant(Def, Literal),
    Alloc(Def, Vec<usize>, Vec<usize>),
    Open(Def),
    View(Def, usize),
    FieldGet(Def, usize, usize),
    Operate(Def, Operator, usize),
    CondBr(usize, usize, usize),
    Br(usize, usize),
    Return(usize),
    Unsupported,
}

pub enum Verdict {
    Rejected,
    Proven,
    // The proof assumes that these operations mean the same in source and target.
    ProvenExcept(Vec<Operator>),
}

}
