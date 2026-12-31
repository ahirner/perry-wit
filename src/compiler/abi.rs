//! Canonical wasm32 layouts at the WIT binding boundary.
use crate::link::canonical::WorldAbi;
use perry_codegen::boundary::{AbiField, AbiKind, AbiType, CanonicalAnchor, SumLayout};
use perry_contract::{
    names::{canonical_type, to_camel_case},
    types::{Contract, project},
};
use perry_wit_diagnostics::{Diagnostic, Result, diag};
use std::{collections::HashMap, sync::Arc};
use wit_parser::{
    Function, Int, Resolve, SizeAlign, Type, TypeDefKind, TypeId, WorldId,
    abi::{FlatTypes, WasmSignature, WasmType},
};

pub(super) struct Layouts<'r> {
    world: WorldAbi<'r>,
    sizes: SizeAlign,
    types: HashMap<Type, Arc<AbiType>>,
    futures: HashMap<TypeId, CanonicalAnchor>,
    byte_stream: Option<CanonicalAnchor>,
}

impl<'r> Layouts<'r> {
    pub(super) fn for_world(resolve: &'r Resolve, world_id: WorldId) -> Result<Self> {
        let mut sizes = SizeAlign::default();
        sizes
            .fill(resolve, world_id)
            .map_err(|e| Diagnostic::internal(e.to_string()))?;
        let mut futures = HashMap::new();
        let mut byte_stream = None;
        let mut stdio_stream = None;
        let world = &resolve.worlds[world_id];
        for (export, items) in [(true, &world.exports), (false, &world.imports)] {
            let prefix = if export { "[export]" } else { "" };
            for entry in perry_contract::world_functions(resolve, items.iter()) {
                let module = match entry.interface {
                    Some(_) => format!("{prefix}{}", resolve.name_world_key(entry.key)),
                    None => format!("{prefix}$root"),
                };
                for (index, ty_id) in entry
                    .function
                    .find_futures_and_streams(resolve)
                    .into_iter()
                    .enumerate()
                {
                    let anchor = || CanonicalAnchor {
                        module: module.clone(),
                        function: entry.function.name.clone(),
                        index: index as u32,
                    };
                    match resolve.types[ty_id].kind {
                        TypeDefKind::Future(_) => {
                            futures.entry(ty_id).or_insert_with(anchor);
                        }
                        TypeDefKind::Stream(Some(Type::U8)) => {
                            // Prefer a binding that survives stripping unused CLI streams.
                            let slot = match module.as_str() {
                                "wasi:cli/stdout@0.3.0"
                                | "wasi:cli/stderr@0.3.0"
                                | "wasi:cli/stdin@0.3.0" => &mut stdio_stream,
                                _ => &mut byte_stream,
                            };
                            slot.get_or_insert_with(anchor);
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(Self {
            world: WorldAbi {
                resolve,
                id: world_id,
            },
            sizes,
            types: HashMap::new(),
            futures,
            byte_stream: byte_stream.or(stdio_stream),
        })
    }

    pub(super) fn world(&self) -> WorldAbi<'r> {
        self.world
    }

    pub(super) fn into_byte_stream(self) -> Option<CanonicalAnchor> {
        self.byte_stream
    }

    fn fields<'a>(&mut self, types: impl Iterator<Item = &'a Type>) -> Result<Vec<AbiField>> {
        self.sizes
            .field_offsets(types)
            .into_iter()
            .map(|(offset, ty)| self.field(*ty, offset.size_wasm32() as u32))
            .collect()
    }

    fn payloads<'a>(
        &mut self,
        tag: Int,
        cases: impl IntoIterator<Item = Option<&'a Type>>,
    ) -> impl FnMut(Option<Type>) -> Result<Option<AbiField>> + '_ {
        let offset = self.sizes.payload_offset(tag, cases).size_wasm32() as u32;
        move |ty| ty.map(|ty| self.field(ty, offset)).transpose()
    }

    pub(super) fn parameters(
        &mut self,
        function: &Function,
        core: &WasmSignature,
    ) -> Result<(Vec<AbiField>, Option<u32>)> {
        let types = || function.params.iter().map(|p| &p.ty);
        let params = self.fields(types())?;
        let area = core
            .indirect_params
            .then(|| self.sizes.record(types()).size.size_wasm32() as u32);
        Ok((params, area))
    }
    pub(super) fn field(&mut self, ty: Type, offset: u32) -> Result<AbiField> {
        Ok(AbiField {
            ty: self.value(ty)?,
            offset,
        })
    }

    pub(super) fn value(&mut self, ty: Type) -> Result<Arc<AbiType>> {
        if let Some(layout) = self.types.get(&ty) {
            return Ok(Arc::clone(layout));
        }
        let layout = self.define(ty)?;
        self.types.insert(ty, Arc::clone(&layout));
        Ok(layout)
    }

    fn define(&mut self, ty: Type) -> Result<Arc<AbiType>> {
        let kind = match project(self.world.resolve, ty, |ty| *ty) {
            Contract::Alias(inner) => return self.value(inner),
            Contract::Char => return Err(unsupported("char")),
            Contract::ErrorContext => return Err(unsupported("error-context")),
            Contract::String => AbiKind::String,
            Contract::Scalar(scalar) => AbiKind::Scalar(scalar),
            Contract::Resource { id, owned } => AbiKind::Resource {
                key: canonical_type(self.world.resolve, id).index() as u32,
                owned,
            },
            Contract::ByteStream => AbiKind::ByteStream,
            Contract::Future(payload) => {
                let Type::Id(id) = ty else {
                    return Err(Diagnostic::internal("WIT future must be a TypeId"));
                };
                let anchor = self.futures.get(&id).cloned().ok_or_else(|| {
                    Diagnostic::internal("WIT future has no canonical anchor in the selected world")
                })?;
                let payload = payload.map(|ty| self.value(ty)).transpose()?;
                AbiKind::Future { payload, anchor }
            }
            Contract::Bytes => AbiKind::List(self.value(Type::U8)?),
            Contract::List(item) => AbiKind::List(self.value(item)?),
            Contract::Tuple(types) => {
                let names = (0..types.len()).map(|i| format!("_{i}"));
                AbiKind::record(ty, names.zip(self.fields(types.iter())?))
            }
            Contract::Record(fields) => {
                let layouts = self.fields(fields.iter().map(|(_, ty)| ty))?;
                let names = fields.into_iter().map(|(name, _)| name);
                AbiKind::record(ty, names.zip(layouts))
            }
            Contract::Option(item) => {
                let offset = self
                    .sizes
                    .payload_offset(Int::U8, [Some(&item)])
                    .size_wasm32() as u32;
                AbiKind::Sum(SumLayout::Option(self.field(item, offset)?))
            }
            Contract::Result { ok, err } => {
                let mut payload = self.payloads(Int::U8, [ok.as_ref(), err.as_ref()]);
                AbiKind::Sum(SumLayout::Result([payload(ok)?, payload(err)?]))
            }
            Contract::Flags(flags) => AbiKind::flags(
                flags.flags.iter().map(|flag| to_camel_case(&flag.name)),
                flags.repr(),
            )
            .ok_or_else(|| {
                diag!(
                    crate::codes::UNSUPPORTED_TYPE,
                    "WIT flags with more than 32 flags are not supported by the compiler yet"
                )
            })?,
            Contract::Enum(e) => AbiKind::Sum(SumLayout::Enum(
                e.tag(),
                e.cases.iter().map(|c| c.name.clone()).collect(),
            )),
            Contract::Variant(tag, cases) => {
                let mut payload = self.payloads(tag, cases.iter().map(|(_, ty)| ty.as_ref()));
                let cases = cases
                    .into_iter()
                    .map(|(name, ty)| Ok((name.to_owned(), payload(ty)?)))
                    .collect::<Result<_>>()?;
                AbiKind::Sum(SumLayout::Variant(tag, cases))
            }
            Contract::Unsupported(name) => return Err(unsupported(name)),
        };
        let mut space = [WasmType::I32; Resolve::MAX_FLAT_PARAMS];
        let mut slots = FlatTypes::new(&mut space);
        let flat = self
            .world
            .resolve
            .push_flat(self.world.id, &ty, &mut slots)
            .then(|| slots.to_vec().into_boxed_slice());
        Ok(Arc::new(AbiType {
            align: self.sizes.align(&ty).align_wasm32(),
            kind,
            flat,
            size: self.sizes.size(&ty).size_wasm32() as u32,
        }))
    }
}

fn unsupported(kind: &str) -> Diagnostic {
    diag!(
        crate::codes::UNSUPPORTED_TYPE,
        "WIT {kind} values are not supported by the compiler yet"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::link::canonical::Requirements;

    #[test]
    fn borrowed_representation_follows_the_defining_interface() -> anyhow::Result<()> {
        let mut resolve = Resolve::default();
        let package = resolve.push_source(
            "handles.wit",
            r#"
package test:handles;
interface handles { resource r; }
interface api {
    use handles.{r as item};
    check: func(a: borrow<item>, b: own<item>);
}
world local { export handles; export api; }
world remote { import handles; export api; }
"#,
        )?;
        for (name, borrowed) in [("local", WasmType::Pointer), ("remote", WasmType::I32)] {
            let world = resolve.select_world(&[package], Some(name))?;
            let mut layouts = Layouts::for_world(&resolve, world)?;
            let entry =
                perry_contract::world_functions(&resolve, resolve.worlds[world].exports.iter())
                    .find(|entry| entry.function.name == "check")
                    .ok_or_else(|| anyhow::anyhow!("missing check export"))?;
            let signature = layouts.world.export_signature(entry.function);
            assert_eq!(signature.params, [borrowed, WasmType::I32]);
            for (param, expected) in entry.function.params.iter().zip(signature.params) {
                let ty = layouts.value(param.ty)?;
                assert_eq!(ty.flat.as_deref(), Some([expected].as_slice()));
                assert_eq!(
                    layouts.sizes.align(&param.ty) == wit_parser::Alignment::Pointer,
                    expected == WasmType::Pointer,
                );
            }
            assert!(!Requirements::for_world(layouts.world).export_realloc);
        }
        Ok(())
    }
}
