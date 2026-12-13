//! Class field declarations and constructor assignments preserved by Perry.
use super::{Access, Expr, MemberKey, Reference, Stmt};
use perry_hir::ir::{Class, ClassField};
use perry_parser::swc_ecma_ast as ast;

pub(crate) fn super_arguments(expr: &Expr) -> Option<crate::source::Arguments<'_>> {
    use crate::source::Arguments;
    match expr {
        Expr::SuperCall(args, _) => Some(Arguments::Plain(args)),
        Expr::SuperCallSpread(args) => Some(Arguments::Spread(args)),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ClassOp<'a> {
    Reference,
    Home(bool),
    Parent(&'a Expr),
    Member(&'a Expr, u32, bool, crate::source::MemberKind),
    Fresh {
        parent: Option<&'a Expr>,
        captures: &'a [Expr],
        statics: FreshStatics<'a>,
    },
}

/// What each evaluation of a class definition runs: the steps that compute member keys into
/// the class environment, then, once it makes the class, the static initializers in source
/// order.
#[derive(Clone, Copy)]
pub(crate) struct FreshStatics<'a> {
    /// The binding through which the class's own code reads the class: itself, or the first
    /// element of it when that code captures it.
    pub(crate) owner: Option<super::LocalId>,
    pub(crate) definition_steps: &'a [Expr],
    named: &'a [(String, Expr)],
    computed: &'a [(String, Expr)],
    order: &'a [perry_hir::ir::ClassFreshStaticInit],
}

/// A static initializer of a class definition.
pub(crate) enum StaticInit<'a> {
    /// A static field: its name or the class environment slot of its computed key, and its
    /// value.
    Field(std::result::Result<&'a str, &'a str>, &'a Expr),
    /// The static method that holds a static block.
    Block(String),
}

impl<'a> FreshStatics<'a> {
    pub(crate) fn initializers(self) -> impl Iterator<Item = Option<StaticInit<'a>>> {
        use perry_hir::ir::ClassFreshStaticInit::*;
        self.order.iter().map(move |init| match *init {
            Named(index) => {
                let (name, value) = self.named.get(usize::try_from(index).ok()?)?;
                Some(StaticInit::Field(Ok(name), value))
            }
            Computed(index) => {
                let (slot, value) = self.computed.get(usize::try_from(index).ok()?)?;
                Some(StaticInit::Field(Err(slot), value))
            }
            Block(index) => Some(StaticInit::Block(static_block(index))),
        })
    }

    pub(crate) fn values(self) -> impl Iterator<Item = &'a Expr> {
        (self.named.iter().chain(self.computed)).map(|(_, value)| value)
    }
}

/// The name of the static method that holds static block `index` of a class.
fn static_block(index: u32) -> String {
    format!("__perry_static_init_{index}")
}

/// Whether the static method `name` holds a static block, which the class runs once it is
/// defined and which is no property of it.
pub(crate) fn is_static_block(name: &str) -> bool {
    name.strip_prefix("__perry_static_init_")
        .is_some_and(|index| index.parse::<u32>().is_ok())
}

pub(crate) fn class_op(expr: &Expr) -> Option<(&str, ClassOp<'_>)> {
    use crate::source::MemberKind::*;
    use ClassOp::*;
    Some(match expr {
        Expr::ClassRef(name) => (name, Reference),
        Expr::ClassMethodHome {
            class_name,
            is_static,
            ..
        } => (class_name, Home(*is_static)),
        Expr::RegisterClassParentDynamic {
            class_name,
            parent_expr,
            ..
        } => (class_name, Parent(parent_expr)),
        Expr::ClassExprFresh {
            template,
            evaluated_parent,
            captured_args,
            definition_steps,
            named_statics,
            computed_statics,
            static_init_order,
            evaluation_owner,
            ..
        } => (
            template,
            Fresh {
                parent: evaluated_parent.as_deref(),
                captures: captured_args,
                statics: FreshStatics {
                    owner: *evaluation_owner,
                    definition_steps,
                    named: named_statics,
                    computed: computed_statics,
                    order: static_init_order,
                },
            },
        ),
        Expr::RegisterClassComputedMethod {
            class_name,
            key_expr,
            definition_order,
            is_static,
            ..
        } => (
            class_name,
            Member(key_expr, *definition_order, *is_static, Method),
        ),
        Expr::RegisterClassComputedAccessor {
            class_name,
            key_expr,
            definition_order,
            is_static,
            getter_name,
            ..
        } => (
            class_name,
            Member(
                key_expr,
                *definition_order,
                *is_static,
                if getter_name.is_some() {
                    Getter
                } else {
                    Setter
                },
            ),
        ),
        _ => return None,
    })
}

pub(crate) fn super_method(expr: &Expr) -> Option<(&str, &[Expr])> {
    match expr {
        Expr::SuperMethodCall { method, args } => Some((method, args)),
        Expr::ObjectSuperMethodCall {
            key,
            receiver,
            args,
            ..
        } if matches!(receiver.as_ref(), Expr::This)
            && let Expr::String(name) = key.as_ref() =>
        {
            Some((name, args))
        }
        _ => None,
    }
}

pub(super) fn preserve_field(property: &mut ast::ClassProp) {
    // HIR omits uninitialized public statics. Their own properties still appear in order.
    if property.is_static && !property.declare && !property.is_abstract && property.value.is_none()
    {
        property.value = Some(ast::Expr::undefined(property.span));
    }
    if property.is_optional
        && let Some(mut annotation) = property.type_ann.take()
    {
        let undefined = Box::new(ast::TsType::TsKeywordType(ast::TsKeywordType {
            span: annotation.span,
            kind: ast::TsKeywordTypeKind::TsUndefinedKeyword,
        }));
        annotation.type_ann = Box::new(
            ast::TsUnionType {
                span: annotation.span,
                types: vec![annotation.type_ann, undefined],
            }
            .into(),
        );
        property.type_ann = Some(annotation);
    }
}

/// Whether no reflection lists `field`: a private name, or a variable of the defining function,
/// which HIR stores on each instance of a class with private or computed fields.
pub(crate) fn hidden_field(field: &ClassField) -> bool {
    private_field(field) || matches!(field.origin, perry_hir::ir::ClassFieldOrigin::Capture)
}

pub(crate) fn private_key(class: perry_hir::ir::ClassId, field: &ClassField) -> Option<String> {
    private_field(field).then(|| perry_hir::private_names::private_value_key(class, &field.name))
}

fn private_field(field: &ClassField) -> bool {
    field.is_private && field.name.starts_with('#')
}

pub(crate) fn direct_constructor(class: &Class) -> bool {
    let Some(ctor) = &class.constructor else {
        return false;
    };
    if ctor.params.len() != class.fields.len() || ctor.body.len() != class.fields.len() {
        return false;
    }
    ctor.body
        .iter()
        .zip(&ctor.params)
        .zip(&class.fields)
        .all(|((stmt, param), field)| {
            field.init.is_none()
                && param.default.is_none()
                && !param.is_rest
                && assigned_parameter(class, stmt, field) == Some(param.id)
        })
}

fn assigned_parameter(class: &Class, stmt: &Stmt, field: &ClassField) -> Option<super::LocalId> {
    let Stmt::Expr(expr) = stmt else { return None };
    if matches!(expr, Expr::PutValueSet { receiver, .. } if !matches!(receiver.as_ref(), Expr::This))
    {
        return None;
    }
    let Reference {
        object,
        key: MemberKey::Named(name, _),
        access: Access::Assign(Expr::LocalGet(id)),
    } = Reference::of(expr)?
    else {
        return None;
    };
    let is_this = match object {
        Expr::PrivateGuard {
            object, class_id, ..
        } if field.is_private && *class_id == class.id => matches!(object.as_ref(), Expr::This),
        expr => matches!(expr, Expr::This),
    };
    (is_this && name == field.name).then_some(*id)
}
