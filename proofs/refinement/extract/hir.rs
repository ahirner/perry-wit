use super::data::{Def, Hir, HirOp, Sort};
use indexmap::IndexSet;
use perry_hir::{
    ir::{Class, Expr, ObjectPart, Stmt},
    types::Type,
};
use perry_input::{
    Program,
    hir_compat::{ExportDeclaration, Target, Witness},
};

fn closed(ty: &Type) -> bool {
    match ty {
        Type::Boolean | Type::Any => true,
        Type::Object(record) => {
            record.index_signature.is_none()
                && record
                    .properties
                    .values()
                    .all(|p| !p.optional && closed(&p.ty))
        }
        _ => false,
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
    names: IndexSet<String>,
    ops: Vec<HirOp>,
}

impl Capture<'_> {
    fn name(&mut self, key: &str) -> usize {
        self.names.insert_full(key.to_owned()).0
    }

    fn object<'a>(
        &mut self,
        fields: impl Iterator<Item = Option<(&'a str, &'a Expr)>>,
    ) -> Option<HirOp> {
        let mut names = Vec::new();
        for field in fields {
            let (key, value) = field?;
            names.push(self.name(key));
            self.expr(value)?;
        }
        Some(HirOp::Object(names))
    }

    fn expr(&mut self, expr: &Expr) -> Option<()> {
        let op = match expr {
            Expr::LocalGet(id) => HirOp::Use(*id as usize),
            Expr::Bool(b) => HirOp::Literal(*b),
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
                HirOp::Get(self.name(property))
            }
            Expr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.expr(condition)?;
                self.expr(then_expr)?;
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
                } if closed(ty) => {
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
                    self.expr(condition)?;
                    for arm in [then_branch.as_slice(), other] {
                        self.ops.push(HirOp::OpenScope);
                        self.tail(arm)?;
                        self.ops.push(HirOp::CloseScope);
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

pub(super) fn extract(program: &Program<'_, '_>) -> (Hir, IndexSet<String>) {
    let [Witness::Export(ExportDeclaration::Source(name), Target::Function(id))] =
        program.exports.as_slice()
    else {
        panic!("expected a single source function export")
    };
    let bodies = &program.source.bodies;
    let f = bodies
        .functions
        .iter()
        .find(|f| f.id == *id)
        .expect("exported function");
    let params = f
        .params
        .iter()
        .map(|p| {
            let ty = if p.ty == Type::Boolean
                && p.default.is_none()
                && !p.optional
                && !p.is_rest
                && p.decorators.is_empty()
                && p.arguments_object.is_none()
            {
                Sort::Bit
            } else {
                Sort::Unsupported
            };
            Def {
                id: p.id as usize,
                ty,
            }
        })
        .collect();
    let mut capture = Capture {
        classes: &bodies.classes,
        names: IndexSet::new(),
        ops: Vec::new(),
    };
    if f.is_async
        || f.is_generator
        || !f.type_params.is_empty()
        || !f.captures.is_empty()
        || !closed(&f.return_type)
        || capture.tail(&f.body).is_none()
    {
        capture.ops.push(HirOp::Unsupported);
    } else {
        capture.ops.push(HirOp::Return);
    }

    // Intern by key order before inspecting the solver or any target layout.
    let mut names = capture.names.clone();
    names.sort_unstable();
    let remap = |index: &mut usize| *index = names.get_index_of(&capture.names[*index]).unwrap();
    for op in &mut capture.ops {
        match op {
            HirOp::Object(keys) => keys.iter_mut().for_each(remap),
            HirOp::Get(key) => remap(key),
            _ => {}
        }
    }
    let symbol = names.insert_full(name.clone()).0;
    (
        Hir {
            symbol,
            params,
            body: capture.ops,
        },
        names,
    )
}
