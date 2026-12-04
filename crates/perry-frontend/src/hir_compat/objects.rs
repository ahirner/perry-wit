use super::{Expr, static_property};
use perry_hir::ir::ClassField;

/// Object fields retained across Perry's duplicate-key and literal-class desugarings.
pub(crate) fn object_literal_pairs<'s>(
    expr: &'s Expr,
    literal: Option<&'s [ClassField]>,
) -> Option<impl Iterator<Item = (&'s str, &'s Expr)> + use<'s>> {
    let (fields, defined, names, args) = match expr {
        Expr::Object(fields) => (&fields[..], &[][..], &[][..], &[][..]),
        Expr::ObjectSpread { parts }
            if parts.iter().all(|part| static_property(part).is_some()) =>
        {
            (&[][..], &parts[..], &[][..], &[][..])
        }
        Expr::New { args, .. } => {
            let fields = literal?;
            if fields.len() != args.len() {
                return None;
            }
            (&[][..], &[][..], fields, &args[..])
        }
        _ => return None,
    };
    Some(
        fields
            .iter()
            .map(|(name, value)| (name.as_str(), value))
            .chain(
                defined
                    .iter()
                    .filter_map(|part| Some((static_property(part)?, part.value()))),
            )
            .chain(names.iter().map(|field| field.name.as_str()).zip(args)),
    )
}

pub(crate) fn literal_option<'s>(
    expr: &'s Expr,
    literal: Option<&'s [ClassField]>,
    key: &str,
) -> Option<&'s Expr> {
    let mut fields = object_literal_pairs(expr, literal)?;
    let (name, value) = fields.next()?;
    (name == key && fields.next().is_none()).then_some(value)
}
