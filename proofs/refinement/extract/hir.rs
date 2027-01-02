use super::{
    Name, Names,
    data::{Def, Hir, HirOp, Literal, Operator, Relation, Scalar, Sort},
};
use perry_hir::{
    analysis::collect_local_refs_stmt,
    ir::{BinaryOp, Class, CompareOp, Expr, Function, ObjectPart, Param, Stmt, UnaryOp},
    types::{Type, TypeParam},
};
use perry_input::{
    Program,
    hir_compat::{ExportDeclaration, Target, Witness},
};
use std::collections::{HashMap, HashSet};

/// The part of a declaration that its callers depend on.
pub(super) struct Callee {
    /// Whether the body reads each parameter. An answer cannot depend on any other argument.
    pub(super) reads: Vec<bool>,
    pub(super) answer: Scalar,
}

/// The declarations by ID. One that no capture can call, or that shares its ID, has no entry.
pub(super) type Callees = HashMap<u32, Callee>;

pub(super) fn callees(functions: &[Function]) -> Callees {
    let mut count = HashMap::new();
    for f in functions {
        *count.entry(f.id).or_insert(0) += 1;
    }
    (functions.iter().filter(|f| count[&f.id] == 1))
        .filter_map(|f| Some((f.id, callee(f)?)))
        .collect()
}

fn callee(f: &Function) -> Option<Callee> {
    if f.is_async || f.is_generator || !f.params.iter().all(plain) {
        return None;
    }
    let (mut read, mut visited) = (Vec::new(), HashSet::new());
    for stmt in &f.body {
        collect_local_refs_stmt(stmt, &mut read, &mut visited);
    }
    Some(Callee {
        reads: f.params.iter().map(|p| read.contains(&p.id)).collect(),
        answer: scalar(&f.type_params, &f.return_type)?,
    })
}

/// Whether a parameter holds exactly the argument of its position.
fn plain(p: &Param) -> bool {
    p.default.is_none()
        && !p.optional
        && !p.is_rest
        && p.decorators.is_empty()
        && p.arguments_object.is_none()
}

/// The kind of a value, where a type parameter in `generics` is opaque like `unknown`.
fn scalar(generics: &[TypeParam], ty: &Type) -> Option<Scalar> {
    match ty {
        Type::Boolean => Some(Scalar::Bit),
        Type::Any
        | Type::Unknown
        | Type::Number
        | Type::String
        | Type::StringLiteral(_)
        | Type::BigInt
        | Type::Null
        | Type::Void => Some(Scalar::Opaque),
        Type::Union(cases) => cases
            .iter()
            .all(|ty| scalar(generics, ty).is_some())
            .then_some(Scalar::Opaque),
        Type::Named(name) | Type::TypeVar(name) => generics
            .iter()
            .any(|generic| generic.name == *name)
            .then_some(Scalar::Opaque),
        _ => None,
    }
}

/// Whether a binding of this type stores a value without converting it.
fn closed(generics: &[TypeParam], ty: &Type) -> bool {
    match ty {
        Type::Object(record) => {
            record.index_signature.is_none()
                && record
                    .properties
                    .values()
                    .all(|p| !p.optional && closed(generics, &p.ty))
        }
        _ => scalar(generics, ty).is_some(),
    }
}

// Perry can spell an object literal as a generated constructor. Read the
// assignments that initialize it, including the identity of each argument.
fn literal(class: &Class) -> Option<Vec<&str>> {
    let constructor = class.constructor.as_ref()?;
    let n = class.fields.len();
    if !class.name.starts_with("__AnonShape_")
        || class.extends.is_some()
        || class.extends_expr.is_some()
        || class.native_extends.is_some()
        || !class.decorators.is_empty()
        || !class.getters.is_empty()
        || !class.setters.is_empty()
        || !class.methods.is_empty()
        || !class.computed_members.is_empty()
        || constructor.body.len() != n
        || constructor.params.len() != n
    {
        return None;
    }
    class
        .fields
        .iter()
        .zip(&constructor.params)
        .zip(&constructor.body)
        .map(|((field, param), stmt)| {
            let Stmt::Expr(Expr::PropertySet {
                object,
                property,
                value,
                ..
            }) = stmt
            else {
                return None;
            };
            (matches!(**object, Expr::This)
                && matches!(**value, Expr::LocalGet(id) if id == param.id)
                && field.name == *property
                && field.key_expr.is_none()
                && field.init.is_none()
                && field.decorators.is_empty()
                && !field.is_private
                && param.default.is_none()
                && !param.is_rest)
                .then_some(property.as_str())
        })
        .collect()
}

struct Capture<'a> {
    classes: &'a [Class],
    callees: &'a Callees,
    generics: &'a [TypeParam],
    names: &'a mut Names,
    ops: Vec<HirOp>,
}

impl Capture<'_> {
    fn property(&mut self, key: &str) -> usize {
        self.names.insert_full(Name::Property(key.to_owned())).0
    }

    fn constant(&mut self, name: Name) -> HirOp {
        HirOp::Literal(Literal::Named(self.names.insert_full(name).0))
    }

    fn named(&mut self, name: Name, result: Scalar) -> Operator {
        Operator::Named(self.names.insert_full(name).0, result)
    }

    /// Operations take one record of their operands by position.
    fn operate(&mut self, operator: Operator, operands: usize) -> HirOp {
        self.ops.push(HirOp::Object((0..operands).collect()));
        HirOp::Operate(operator)
    }

    fn truth(&mut self, condition: &Expr) -> Option<()> {
        self.expr(condition)?;
        let operation = self.operate(Operator::Truthy, 1);
        self.ops.push(operation);
        Some(())
    }

    fn negate(&mut self) -> HirOp {
        self.ops.extend([
            HirOp::Then,
            HirOp::Literal(Literal::Bit(false)),
            HirOp::Else,
            HirOp::Literal(Literal::Bit(true)),
        ]);
        HirOp::Conditional
    }

    fn compare(&mut self, op: CompareOp) -> HirOp {
        let (operator, holds) = match op {
            CompareOp::Eq => (Operator::Compare(Relation::Equal), true),
            CompareOp::Ne => (Operator::Compare(Relation::Equal), false),
            CompareOp::LooseEq => (self.named(Name::Operator("=="), Scalar::Bit), true),
            CompareOp::LooseNe => (self.named(Name::Operator("=="), Scalar::Bit), false),
            CompareOp::Lt => (Operator::Compare(Relation::Less), true),
            CompareOp::Le => (Operator::Compare(Relation::LessEqual), true),
            CompareOp::Gt => (Operator::Compare(Relation::Greater), true),
            CompareOp::Ge => (Operator::Compare(Relation::GreaterEqual), true),
        };
        let operation = self.operate(operator, 2);
        if holds {
            return operation;
        }
        self.ops.push(operation);
        self.negate()
    }

    fn call(&mut self, id: u32, args: &[Expr]) -> Option<HirOp> {
        let callee = self.callees.get(&id)?;
        if args.len() != callee.reads.len() {
            return None;
        }
        for (arg, &read) in args.iter().zip(&callee.reads) {
            self.expr(arg)?;
            if !read {
                // `(arg, unread)` as `{ 0: arg, 1: unread }[1]`.
                let unread = self.constant(Name::Unread);
                self.ops
                    .extend([unread, HirOp::Object(vec![0, 1]), HirOp::Get(1)]);
            }
        }
        let operator = self.named(Name::Function(id), callee.answer);
        Some(self.operate(operator, args.len()))
    }

    fn object<'a>(
        &mut self,
        fields: impl Iterator<Item = Option<(&'a str, &'a Expr)>>,
    ) -> Option<HirOp> {
        let mut names = Vec::new();
        for field in fields {
            let (key, value) = field?;
            names.push(self.property(key));
            self.expr(value)?;
        }
        Some(HirOp::Object(names))
    }

    fn expr(&mut self, expr: &Expr) -> Option<()> {
        let op = match expr {
            Expr::LocalGet(id) => HirOp::Use(*id as usize),
            Expr::Bool(b) => HirOp::Literal(Literal::Bit(*b)),
            Expr::Number(n) => HirOp::Literal(Literal::Number(n.to_bits())),
            Expr::Integer(n) => HirOp::Literal(Literal::Number((*n as f64).to_bits())),
            Expr::String(text) => self.constant(Name::Text(text.clone())),
            Expr::Null => self.constant(Name::Null),
            Expr::Undefined => self.constant(Name::Undefined),
            Expr::Binary {
                op, left, right, ..
            } => {
                self.expr(left)?;
                self.expr(right)?;
                let operator = self.named(Name::Operator(binary(*op)), Scalar::Opaque);
                self.operate(operator, 2)
            }
            Expr::Compare {
                op, left, right, ..
            } => {
                self.expr(left)?;
                self.expr(right)?;
                self.compare(*op)
            }
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => {
                self.truth(operand)?;
                self.negate()
            }
            Expr::Unary { op, operand } => {
                self.expr(operand)?;
                let operator = self.named(Name::Operator(unary(*op)), Scalar::Opaque);
                self.operate(operator, 1)
            }
            Expr::Call { callee, args, .. } => {
                let Expr::FuncRef(id) = **callee else {
                    return None;
                };
                self.call(id, args)?
            }
            Expr::Object(fields) => self.object(
                fields
                    .iter()
                    .map(|(key, value)| Some((key.as_str(), value))),
            )?,
            Expr::ObjectSpread { parts } => self.object(parts.iter().map(|part| match part {
                ObjectPart::Define(key, value) => Some((key.as_str(), value)),
                _ => None,
            }))?,
            Expr::New {
                class_name,
                args,
                type_args,
                cap_args_appended: 0,
                ..
            } if type_args.is_empty() => {
                let class = self
                    .classes
                    .iter()
                    .find(|class| class.name == *class_name)?;
                let fields = literal(class)?;
                if fields.len() != args.len() {
                    return None;
                }
                self.object(fields.into_iter().zip(args).map(Some))?
            }
            Expr::PropertyGet {
                object, property, ..
            } => {
                self.expr(object)?;
                HirOp::Get(self.property(property))
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.truth(condition)?;
                self.ops.push(HirOp::Then);
                self.expr(then_expr)?;
                self.ops.push(HirOp::Else);
                self.expr(else_expr)?;
                HirOp::Conditional
            }
            _ => return None,
        };
        self.ops.push(op);
        Some(())
    }

    fn tail(&mut self, mut body: &[Stmt]) -> Option<()> {
        while let Some((stmt, rest)) = body.split_first() {
            match stmt {
                Stmt::Let {
                    id,
                    mutable: false,
                    lexical: true,
                    init: Some(expr),
                    ty,
                    ..
                } if closed(self.generics, ty) => {
                    self.expr(expr)?;
                    self.ops.push(HirOp::Bind(*id as usize));
                }
                Stmt::Return(Some(expr), _) if rest.is_empty() => return self.expr(expr),
                Stmt::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    let other = match else_branch {
                        Some(branch) if rest.is_empty() => branch,
                        None => rest,
                        _ => return None,
                    };
                    self.truth(condition)?;
                    for (enter, arm) in
                        [(HirOp::Then, then_branch.as_slice()), (HirOp::Else, other)]
                    {
                        self.ops.push(enter);
                        self.tail(arm)?;
                    }
                    self.ops.push(HirOp::Conditional);
                    return Some(());
                }
                _ => return None,
            }
            body = rest;
        }
        None
    }
}

fn binary(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Mod => "%",
        BinaryOp::Pow => "**",
        BinaryOp::BitAnd => "&",
        BinaryOp::BitOr => "|",
        BinaryOp::BitXor => "^",
        BinaryOp::Shl => "<<",
        BinaryOp::Shr => ">>",
        BinaryOp::UShr => ">>>",
    }
}

pub(super) fn unary(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Neg => "unary -",
        UnaryOp::Pos => "unary +",
        UnaryOp::BitNot => "~",
        UnaryOp::Not => "!",
    }
}

pub(super) fn exported<'p>(program: &'p Program<'_, '_>) -> (Name, &'p Function) {
    let [Witness::Export(ExportDeclaration::Source(name), Target::Function(id))] =
        program.exports.as_slice()
    else {
        panic!("expected a single source function export")
    };
    let function = (program.source.bodies.functions.iter())
        .find(|f| f.id == *id)
        .expect("exported function");
    (Name::Export(name.clone()), function)
}

pub(super) fn extract(
    program: &Program<'_, '_>,
    callees: &Callees,
    (name, f): (Name, &Function),
    names: &mut Names,
) -> Hir {
    let params = f
        .params
        .iter()
        .map(|p| {
            let ty = match scalar(&f.type_params, &p.ty) {
                Some(Scalar::Bit) if plain(p) => Sort::Bit,
                Some(Scalar::Opaque) if plain(p) => Sort::Opaque,
                _ => Sort::Unsupported,
            };
            Def {
                id: p.id as usize,
                ty,
            }
        })
        .collect();
    let symbol = names.insert_full(name).0;
    let mut capture = Capture {
        classes: &program.source.bodies.classes,
        callees,
        generics: &f.type_params,
        names,
        ops: Vec::new(),
    };
    if f.is_async
        || f.is_generator
        || !f.captures.is_empty()
        || !closed(&f.type_params, &f.return_type)
        || capture.tail(&f.body).is_none()
    {
        capture.ops.push(HirOp::Unsupported);
    }
    Hir {
        symbol,
        params,
        body: capture.ops,
    }
}
