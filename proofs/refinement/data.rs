super::verus! {

pub struct Hir {
    pub symbol: usize,
    pub params: Vec<Def>,
    pub body: Vec<HirOp>,
}

pub enum HirOp {
    Use(usize),
    Literal(bool),
    Object(Vec<usize>),
    Get(usize),
    Conditional,
    OpenScope,
    CloseScope,
    Bind(usize),
    Unsupported,
}

#[derive(Clone, Copy)]
pub enum Sort {
    Bit,
    Record(usize),
    Open,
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

pub struct Mir {
    pub symbol: usize,
    pub inputs: Vec<Sort>,
    pub output: Sort,
    pub entry: usize,
    pub args: Vec<Def>,
    pub layouts: Vec<Vec<Slot>>,
    pub body: Vec<MirOp>,
}

pub enum MirOp {
    Block(usize, Vec<Def>),
    Constant(Def, bool),
    Alloc(Def, Vec<usize>, Vec<usize>),
    Open(Def),
    Box(Def, usize),
    FieldGet(Def, usize, usize),
    CondBr(usize, usize, usize),
    Br(usize, usize),
    Return(usize),
    Unsupported,
}

}
