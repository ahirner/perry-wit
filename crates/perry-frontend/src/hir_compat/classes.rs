//! Class field declarations and constructor assignments preserved by Perry.
use super::{Expr, MemberKey, Stmt, member_assignment};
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
        simple: bool,
    },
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
            computed_keys,
            ..
        } => (
            template,
            Fresh {
                parent: evaluated_parent.as_deref(),
                captures: captured_args,
                simple: definition_steps.is_empty()
                    && named_statics.is_empty()
                    && computed_keys.is_empty(),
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

pub(super) fn preserve_field_type(property: &mut ast::ClassProp) {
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

pub(crate) fn private_field(field: &ClassField) -> bool {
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
    let (object, MemberKey::Named(name, _), Expr::LocalGet(id)) = member_assignment(expr)? else {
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
