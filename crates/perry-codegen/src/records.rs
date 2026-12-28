//! Native record layouts shared by storage and boundary conversion.
use crate::repr::{Repr, repr};
use indexmap::IndexMap;
use perry_abi::layout::record;
use perry_mir::{PlironResultExt as _, RecordType};
use perry_wit_diagnostics::{Diagnostic, Result, bail_diag, codes, diag};
use pliron::{
    context::Context,
    r#type::{TypeHandle, Typed, TypedHandle},
};
use std::collections::{HashMap, HashSet};
#[derive(Clone, Copy)]
pub(crate) struct RecordField {
    pub(crate) index: u32,
    pub(crate) offset: u32,
    pub(crate) ty: TypeHandle,
    pub(crate) repr: Repr,
}

pub(crate) struct RecordLayout {
    pub(crate) record: TypedHandle<RecordType>,
    pub(crate) fields: IndexMap<String, RecordField>,
    pub(crate) size: u32,
}

impl RecordLayout {
    pub(crate) fn pointer_offsets(&self, retains_json: bool) -> impl Iterator<Item = u32> + '_ {
        self.fields
            .values()
            .filter(|field| field.repr == Repr::Ref)
            .map(|field| field.offset)
            .chain(retains_json.then_some(record::JSON))
    }

    pub(crate) fn field(&self, ctx: &Context, name: &str) -> Result<RecordField> {
        self.fields.get(name).copied().ok_or_else(|| {
            diag!(
                codes::CONTRACT_MISMATCH,
                "TypeScript type {} has no field {name}",
                self.record.deref(ctx).name()
            )
        })
    }
}

pub(crate) struct RecordLayouts {
    native: HashMap<TypedHandle<RecordType>, RecordLayout>,
    pub(super) completion_error: TypedHandle<RecordType>,
    pub(super) resources: HashSet<u32>,
}

impl RecordLayouts {
    pub(super) fn prepare(
        ctx: &Context,
        functions: &[pliron::builtin::ops::FuncOp],
    ) -> Result<Self> {
        let string = perry_mir::StringType::get(ctx).into();
        let completion_error = RecordType::get(
            ctx,
            pliron::ident!("perry_completion_error"),
            Some(vec![("message".into(), string), ("name".into(), string)]),
        )
        .to_diag(ctx)?;
        let roots = functions
            .iter()
            .flat_map(|f| perry_mir::function_values::<Vec<_>>(ctx, f))
            .map(|value| value.get_type(ctx))
            .chain([completion_error.into()]);
        let mut native = HashMap::new();
        let mut resources = HashSet::new();
        for ty in perry_mir::nested_types(ctx, roots) {
            if let Some(resource) = perry_mir::typed::<perry_mir::ResourceType>(ctx, ty) {
                resources.insert(resource.deref(ctx).key());
            }
            let Some(record) = perry_mir::typed::<RecordType>(ctx, ty) else {
                continue;
            };
            let definition = record.deref(ctx);
            let Ok(members) = definition.fields() else {
                continue;
            };
            let mut size = record::HEADER;
            let fields = members
                .iter()
                .enumerate()
                .map(|(index, (name, ty))| {
                    let field = RecordField {
                        index: index as u32,
                        offset: size,
                        ty: *ty,
                        repr: repr(ctx, *ty)?,
                    };
                    size += field.repr.elements().stride();
                    Ok((name.clone(), field))
                })
                .collect::<Result<_>>()?;
            native.insert(
                record,
                RecordLayout {
                    record,
                    fields,
                    size,
                },
            );
        }
        Ok(Self {
            native,
            resources,
            completion_error,
        })
    }

    pub(crate) fn get(
        &self,
        ctx: &Context,
        record: TypedHandle<RecordType>,
    ) -> Result<&RecordLayout> {
        self.native.get(&record).ok_or_else(|| {
            Diagnostic::internal(format!(
                "missing record layout for {}",
                record.deref(ctx).name()
            ))
        })
    }
}
impl RecordLayouts {
    pub(crate) fn boundary_record(
        &self,
        ctx: &Context,
        mir_ty: TypeHandle,
    ) -> Result<&RecordLayout> {
        let Some(record) = RecordType::data_record(ctx, mir_ty) else {
            bail_diag!(
                codes::CONTRACT_MISMATCH,
                "WIT record needs a TypeScript object type"
            )
        };
        self.get(ctx, record)
    }
}
