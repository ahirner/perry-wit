super::scalars! {

#[derive(Clone, Copy)]
pub(super) enum Header {
    Resuming,
    Slot(usize),
}

#[derive(Clone, Copy)]
pub struct Constant {
    pub local: usize,
    pub function: usize,
}

#[derive(Clone, Copy)]
pub enum Leaf {
    Undefined,
    Null,
    Bit(bool),
    // The bits of an IEEE 754 double.
    Number(u64),
    Text(usize),
    BigInt(usize),
    // An object whose properties hold data, with its layout and identity. Only the types of
    // the target can tell.
    Record(usize, usize),
    // Any other object.
    Object(usize),
    // The identity of a declared function.
    Function(usize),
    // The identity of a function that captures nothing. Every evaluation creates a new one,
    // but only a comparison of two such functions could tell.
    Anonymous,
}

#[derive(Clone, Copy)]
pub enum Relation {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

// An operation takes one row that holds its operands by position or by property.
#[derive(Clone, Copy)]
pub enum Operator {
    Truthy,
    Not,
    Nullish,
    Equal,
    Compare(Relation),
    // Create an object from a literal of one shape.
    New(usize),
    Get(usize),
    Set(usize),
    // Create a function that captures the row.
    Closure(usize),
    // Call the value at position 0.
    Apply,
    // Call known code, with its environment at position 0.
    Call(usize),
    Named(usize),
    // Create the cell of a variable. An empty row leaves it uninitialized.
    Cell(usize),
    Ready,
    Read,
    Write,
    Initialize,
}

#[derive(Clone, Copy)]
pub enum Kind {
    Undefined,
    Null,
    Boolean,
    Number,
    Text,
    BigInt,
    // A record with its layout.
    Record(usize),
    // A record with any layout.
    AnyRecord,
    Function(usize),
    // The function that captures nothing and has this identity.
    Bare(usize, Leaf),
}

}

super::verus! {

pub struct SourceModule {
    pub functions: Vec<Hir>,
    pub constants: Vec<Constant>,
}

pub struct TargetModule {
    pub functions: Vec<Mir>,
    pub constants: Vec<Constant>,
    // Export names on functions without a source instance.
    pub unbound_exports: Vec<usize>,
}

// Parameters follow the captured values in the scope of the body.
pub struct Hir {
    pub exports: Vec<usize>,
    pub converted: Vec<Option<Kind>>,
    pub symbol: usize,
    pub captures: Vec<usize>,
    pub params: Vec<usize>,
    // The variables whose cells stay in this activation. A wrong entry only loses the proof.
    pub private: Vec<usize>,
    pub body: Block,
}

pub enum Block {
    // Entry runs once. Each transfer to the header starts one more iteration.
    Loop(Box<Block>, Box<Block>),
    Repeat(Box<Fields>),
    End,
    Let(usize, Box<Expr>, Box<Block>),
    Evaluate(Box<Expr>, Box<Block>),
    If(Box<Expr>, Box<Block>, Box<Block>, Box<Block>),
    Return(Box<Expr>),
    Unsupported,
}

pub struct Handler {
    pub binding: usize,
    pub body: Box<Expr>,
}

pub enum Expr {
    Carried(usize),
    Local(usize),
    Atom(Leaf),
    Function(usize),
    Operate(Operator, Box<Fields>),
    Invoke(Box<Fields>, Option<Box<Handler>>),
    Assign(usize, Box<Expr>),
    Let(usize, Box<Expr>, Box<Expr>),
    Conditional(Box<Expr>, Box<Expr>, Box<Expr>),
    // The cell of a declaration, with its initial value.
    Cell(usize, Box<Fields>),
    Throw(Box<Expr>),
    Unsupported,
}

pub enum Fields {
    End,
    Field(usize, Box<Expr>, Box<Fields>),
}

// The host passes the arguments of an export by position.
#[derive(Clone, Copy)]
pub enum Linkage {
    Export,
    Internal,
}

#[derive(Clone, Copy)]
pub enum Held {
    Environment,
    Parameter(usize),
}

#[derive(Clone, Copy)]
pub struct Argument {
    pub id: usize,
    pub held: Held,
}

#[derive(Clone, Copy)]
pub struct Operand {
    pub name: usize,
    pub kind: Kind,
}

// What an operation results in if its operands have these kinds.
pub struct Answer {
    pub operator: Operator,
    pub operands: Vec<Operand>,
    pub kind: Kind,
    pub captures: Vec<Option<Kind>>,
}

// A value crossing a call boundary, including the environment of a closure.
pub struct Contract {
    pub kind: Option<Kind>,
    pub captures: Vec<Option<Kind>>,
}

// What the types of a well-typed target tell about the source.
pub struct Facts {
    pub(super) carried: Vec<Option<Kind>>,
    // The captured values, then the parameters.
    pub inputs: Vec<Contract>,
    // What operations result in.
    pub answers: Vec<Answer>,
}

pub struct Mir {
    pub instance: usize,
    pub exports: Vec<usize>,
    pub captures: usize,
    pub result: Contract,
    pub symbol: usize,
    pub linkage: Linkage,
    pub args: Vec<Argument>,
    pub facts: Facts,
    // The variables whose cells stay in this activation. A wrong entry only loses the proof.
    pub private: Vec<usize>,
    pub body: Vec<MirOp>,
}

#[derive(Clone, Copy)]
pub struct Slot {
    pub name: usize,
    pub value: usize,
}

pub struct Edge {
    pub label: usize,
    pub args: Vec<usize>,
}

pub enum MirOp {
    Header(usize, Header),
    Backedge(usize),
    Block(usize, Vec<usize>),
    Atom(usize, Leaf),
    // A declared function.
    Function(usize, usize),
    Copy(usize, usize),
    Row(usize, Vec<Slot>),
    Project(usize, usize, usize),
    Environment(usize, usize),
    Operate(usize, Operator, usize),
    // Result, code, arguments, specialization and optional landing pad.
    Invoke(usize, usize, usize, usize, Option<usize>),
    Cell(usize, usize, usize),
    CondBr(usize, Edge, Edge),
    Br(Edge),
    Return(usize),
    Throw(usize),
    Unsupported,
}

// Which executions a proof covers.
#[derive(Clone, Copy)]
pub enum Scope {
    Every,
    // A local proof. Module validation checks the internal premises separately.
    Typed,
}

pub enum Judgment {
    UnsupportedSource,
    NotCompiled,
    NotExported,
    UnsupportedTarget,
    OutOfBudget,
    Different(usize),
    Proven(Scope, Vec<Operator>),
}

pub struct Report {
    pub outcomes: Vec<Judgment>,
    pub linked: bool,
}

}
