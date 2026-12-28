//! Canonical parameter records when the flat argument limit is exceeded.
use super::*;
use perry_wit_diagnostics::Diagnostic;

pub(super) fn lift_parameters(
    body: &mut Body<'_, '_>,
    ctx: &mut Context,
    export: &Export,
    mir: &[TypeHandle],
    mut flat: &[Value],
) -> Result<Vec<Value>> {
    let area = export
        .indirect_size
        .map(|_| {
            flat.split_off_first()
                .copied()
                .ok_or_else(|| Diagnostic::internal("missing indirect parameter record"))
        })
        .transpose()?;
    let mut source = match area {
        Some(area) => Canonical::Memory(area, 0),
        None => Canonical::Flat(&mut flat),
    };
    let mut args = Vec::with_capacity(export.params.len());
    for (i, (ty, &mir)) in export.params.iter().zip(mir).enumerate() {
        args.push(
            crate::boundary::lift::lift_abi(body, ctx, &ty.ty, mir, source.at(ty.offset))
                .map_err(|e| e.with_fallback_span(export.annotation(i)))?,
        );
    }
    if body.state.collectible
        && let Some(area) = area
    {
        body.runtime_void(ctx, Runtime::CabiRelease, vec![area]);
    }
    Ok(args)
}
