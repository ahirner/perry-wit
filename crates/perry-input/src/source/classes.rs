//! Class field declarations and constructor assignments preserved by Perry.
use crate::expressions::{Access, MemberKey, Reference};
use perry_hir::ir::{Class, ClassField};
use perry_hir::{
    ir::{Expr, Stmt},
    types::LocalId,
};
use perry_parser::swc_ecma_ast as ast;
use swc_common::util::take::Take;

pub fn super_arguments(expr: &Expr) -> Option<crate::source::Arguments<'_>> {
    use crate::source::Arguments;
    match expr {
        Expr::SuperCall(args, _) => Some(Arguments::Plain(args)),
        Expr::SuperCallSpread(args) => Some(Arguments::Spread(args)),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub enum ClassOp<'a> {
    Reference,
    Home(bool),
    Parent(&'a Expr),
    StaticField(FieldKey<'a>, &'a Expr),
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
pub struct FreshStatics<'a> {
    /// The binding through which the class's own code reads the class: itself, or the first
    /// element of it when that code captures it.
    pub owner: Option<LocalId>,
    pub definition_steps: &'a [Expr],
    named: &'a [(String, Expr)],
    computed: &'a [(String, Expr)],
    order: &'a [perry_hir::ir::ClassFreshStaticInit],
}

/// A static initializer of a class definition.
pub enum StaticInit<'a> {
    Field(FieldKey<'a>, &'a Expr),
    /// The static method that holds a static block.
    Block(String),
}

impl<'a> FreshStatics<'a> {
    pub fn initializers(self) -> impl Iterator<Item = Option<StaticInit<'a>>> {
        use perry_hir::ir::ClassFreshStaticInit::*;
        self.order.iter().map(move |init| match *init {
            Named(index) => {
                let (name, value) = self.named.get(usize::try_from(index).ok()?)?;
                Some(StaticInit::Field(FieldKey::named(name), value))
            }
            Computed(index) => {
                let (slot, value) = self.computed.get(usize::try_from(index).ok()?)?;
                Some(StaticInit::Field(FieldKey::Computed(slot), value))
            }
            Block(index) => Some(StaticInit::Block(static_block(index))),
        })
    }

    pub fn values(self) -> impl Iterator<Item = &'a Expr> {
        (self.named.iter().chain(self.computed)).map(|(_, value)| value)
    }
}

/// The name of the static method that holds static block `index` of a class.
fn static_block(index: u32) -> String {
    format!("__perry_static_init_{index}")
}

/// Whether the static method `name` holds a static block, which the class runs once it is
/// defined and which is no property of it.
pub fn is_static_block(name: &str) -> bool {
    name.strip_prefix("__perry_static_init_")
        .is_some_and(|index| index.parse::<u32>().is_ok())
}

/// A named static slot can appear as its own HIR operation or as a member of a class reference.
pub fn static_slot(expr: &Expr) -> Option<(&Expr, &str, &str, Access<'_>)> {
    match expr {
        Expr::StaticFieldGet {
            class_name,
            field_name,
        } => Some((expr, class_name, field_name, Access::Read)),
        Expr::StaticFieldSet {
            class_name,
            field_name,
            value,
            ..
        } => Some((expr, class_name, field_name, Access::Assign(value))),
        _ => {
            let Reference {
                object: object @ Expr::ClassRef(class),
                key: MemberKey::Named(field, _),
                access,
            } = Reference::of(expr)?
            else {
                return None;
            };
            Some((object, class, field, access))
        }
    }
}

pub fn class_op(expr: &Expr) -> Option<(&str, ClassOp<'_>)> {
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
        Expr::ClassStaticSymbolSet {
            class_name,
            key,
            value,
        } if let Expr::PropertyGet {
            property, object, ..
        } = key.as_ref()
            && matches!(object.as_ref(),Expr::ClassRef(owner) if owner==class_name) =>
        {
            (class_name, StaticField(FieldKey::Computed(property), value))
        }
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

pub enum SuperAccess<'h> {
    Get,
    Set(&'h Expr),
    Call(&'h [Expr]),
}

impl<'h> SuperAccess<'h> {
    pub fn arguments(&self) -> &'h [Expr] {
        match self {
            Self::Get => &[],
            Self::Set(value) => std::slice::from_ref(value),
            Self::Call(args) => args,
        }
    }
}

pub struct SuperMember<'h> {
    /// Object methods capture the home object. A class method can use its class environment.
    pub home: Option<(&'h Expr, &'h Expr)>,
    pub key: MemberKey<'h>,
    pub access: SuperAccess<'h>,
}

pub fn super_member(expr: &Expr) -> Option<SuperMember<'_>> {
    use SuperAccess::*;
    let captured =
        |home, receiver, key, access| (Some((home, receiver)), MemberKey::computed(key, 0), access);
    let (home, key, access) = match expr {
        Expr::SuperMethodCall { method, args } => (None, MemberKey::Named(method, 0), Call(args)),
        Expr::SuperPropertyGet { property } => (None, MemberKey::Named(property, 0), Get),
        Expr::SuperPropertySet { key, value, .. } => {
            (None, MemberKey::computed(key, 0), Set(value))
        }
        Expr::ObjectSuperMethodCall {
            home,
            key,
            receiver,
            args,
            ..
        } => captured(home.as_ref(), receiver.as_ref(), key, Call(args)),
        Expr::ObjectSuperPropertyGet {
            home,
            key,
            receiver,
        } => captured(home.as_ref(), receiver.as_ref(), key, Get),
        Expr::ObjectSuperPropertySet {
            home,
            key,
            value,
            receiver,
        } => captured(home.as_ref(), receiver.as_ref(), key, Set(value)),
        _ => return None,
    };
    Some(SuperMember { home, key, access })
}

/// Perry merges named class members of the same spelling. A public "#x" must
/// reach computed-key lowering before it could replace the private `#x`.
pub(crate) fn preserve_member(member: &mut ast::ClassMember) {
    let key = match member {
        ast::ClassMember::ClassProp(field) => {
            preserve_field(field);
            &mut field.key
        }
        ast::ClassMember::Method(method) => &mut method.key,
        _ => return,
    };
    let text = match key {
        ast::PropName::Str(text) => text,
        ast::PropName::Computed(computed) => {
            let ast::Expr::Lit(ast::Lit::Str(text)) = computed.expr.unwrap_parens_mut() else {
                return;
            };
            text
        }
        _ => return,
    };
    if text.value.as_str().is_some_and(|s| s.starts_with('#')) {
        let span = text.span;
        *key = ast::PropName::Computed(ast::ComputedPropName {
            span,
            expr: Box::new(keep_expression(ast::Lit::Str(text.take()).into(), span)),
        });
    }
}

fn preserve_field(property: &mut ast::ClassProp) {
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

#[derive(Clone, Copy)]
pub struct PrivateName<'a> {
    pub owner: crate::source::ClassId,
    pub text: &'a str,
    pub is_static: bool,
    kind: u8,
}

impl<'a> PrivateName<'a> {
    pub fn of(expr: &'a Expr) -> Option<(Self, &'a Expr)> {
        let (class_id, field_name, kind, is_static, object) = match expr {
            Expr::PrivateBrandCheck {
                class_id,
                field_name,
                kind,
                is_static,
                object,
                ..
            } => (class_id, field_name, kind, *is_static, object),
            Expr::PrivateGuard {
                class_id,
                field_name,
                kind,
                op,
                object,
                ..
            } => (class_id, field_name, kind, *op >= 2, object),
            _ => return None,
        };
        Some((
            Self {
                owner: crate::source::ClassId(*class_id),
                text: field_name,
                is_static,
                kind: *kind,
            },
            object,
        ))
    }

    pub fn field(self) -> bool {
        self.kind == 0
    }

    pub fn setter_only(self) -> bool {
        self.kind == 3
    }

    pub fn key(self) -> std::borrow::Cow<'a, str> {
        if self.field() && !self.is_static {
            perry_hir::private_names::private_value_key(self.owner.0, self.text).into()
        } else {
            self.text.into()
        }
    }
}

#[derive(Clone, Copy)]
pub enum FieldKey<'a> {
    Public(&'a str),
    Private(&'a str),
    Capture(&'a str),
    Computed(&'a str),
}

impl<'a> FieldKey<'a> {
    pub(crate) fn named(name: &'a str) -> Self {
        if name.starts_with('#') {
            Self::Private(name)
        } else {
            Self::Public(name)
        }
    }

    pub fn of(field: &'a ClassField) -> Self {
        if field.key_expr.is_some() {
            Self::Computed(&field.name)
        } else if matches!(field.origin, perry_hir::ir::ClassFieldOrigin::Capture) {
            Self::Capture(&field.name)
        } else if field.is_private {
            Self::named(&field.name)
        } else {
            Self::Public(&field.name)
        }
    }

    pub fn hidden(self) -> bool {
        matches!(self, Self::Private(_) | Self::Capture(_))
    }
}

pub fn hidden_field(field: &ClassField) -> bool {
    FieldKey::of(field).hidden()
}

pub fn direct_constructor(class: &Class) -> bool {
    let Some(ctor) = &class.constructor else {
        return false;
    };
    if ctor.params.len() != class.fields.len() || ctor.body.len() != class.fields.len() {
        return false;
    }
    (ctor.params.iter())
        .zip(&class.fields)
        .enumerate()
        .all(|(index, (param, field))| {
            field.init.is_none()
                && param.default.is_none()
                && !param.is_rest
                && matches!(assigned_value(class, index), Some(Expr::LocalGet(id)) if *id == param.id)
        })
}

pub fn assigned_value(class: &Class, index: usize) -> Option<&Expr> {
    let field = class.fields.get(index)?;
    let Stmt::Expr(expr) = class.constructor.as_ref()?.body.get(index)? else {
        return None;
    };
    if matches!(expr, Expr::PutValueSet { receiver, .. } if !matches!(receiver.as_ref(), Expr::This))
    {
        return None;
    }
    let Reference {
        object,
        key: MemberKey::Named(name, _),
        access: Access::Assign(value),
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
    (is_this && name == field.name).then_some(value)
}

pub(crate) fn keep_expression(expr: ast::Expr, span: swc_common::Span) -> ast::Expr {
    ast::SeqExpr {
        span,
        exprs: vec![Box::new(expr)],
    }
    .into()
}
