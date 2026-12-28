//! Canonical bindings for the functions exposed by the frontend's WIT source view.
use super::abi::Layouts;
use perry_codegen::abi::Import;
use perry_input::wit::WorldTypes;

pub(super) fn bindings<'r, 'w: 'r>(
    abi: crate::link::canonical::WorldAbi<'w>,
    layouts: &mut Layouts<'w>,
    interfaces: &'r std::collections::HashSet<String>,
) -> perry_wit_diagnostics::Result<(WorldTypes<'r>, Vec<Import>)> {
    WorldTypes::with_imports(
        abi.resolve,
        abi.id,
        interfaces,
        |module, binding, function| {
            let result = function
                .result
                .map(|ty| layouts.value(ty))
                .transpose()
                .ok()?;
            let core = abi.import_signature(function);
            let (params, indirect_size) = layouts.parameters(function, &core).ok()?;
            Some(Import {
                binding: binding.into(),
                module: module.into(),
                name: function.name.clone(),
                params,
                indirect_size,
                result,
                asynchronous: function.kind.is_async(),
                signature: core,
            })
        },
    )
}
