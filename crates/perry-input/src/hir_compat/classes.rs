use perry_parser::swc_ecma_ast as ast;
use swc_common::util::take::Take;

/// Perry merges named class members of the same spelling. A public "#x" must
/// reach computed-key lowering before it could replace the private `#x`.
pub(super) fn preserve_member(member: &mut ast::ClassMember) {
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
            expr: Box::new(super::keep_expression(
                ast::Lit::Str(text.take()).into(),
                span,
            )),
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
