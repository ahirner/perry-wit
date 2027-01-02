//! Types of the `perry` dialect.
use crate::join::Monotone;
use pliron::{
    builtin::attributes::StringAttr,
    combine::{Parser, between, optional, token},
    common_traits::Verify,
    context::Context,
    derive::pliron_type,
    dict_key,
    identifier::Identifier,
    input_err_noloc,
    irfmt::parsers::{delimited_list_parser, location, spaced, type_parser},
    parsable::{IntoParseResult, Parsable, ParseResult, StateStream},
    printable::{self, Printable},
    result::Result,
    r#type::{Type, TypeHandle, TypedHandle},
};

mod carrier;
pub(crate) use carrier::Carrier;
pub use carrier::Holder;
mod storage;
pub use storage::*;
mod kinds;
pub use kinds::*;
mod records;
pub use records::RecordLayouts;

/// `ty` as a `T` when it is one. Unlike [TypedHandle::from_handle], a mismatch does not print
/// both types into an error, so this is the type test for hot paths.
pub fn typed<T: Type>(ctx: &Context, ty: TypeHandle) -> Option<TypedHandle<T>> {
    if ty.deref(ctx).is::<T>() {
        TypedHandle::from_handle(ty, ctx).ok()
    } else {
        None
    }
}

/// Each reachable MIR storage type once, including roots and opaque record declarations.
pub fn nested_types(
    ctx: &Context,
    roots: impl IntoIterator<Item = TypeHandle>,
) -> impl Iterator<Item = TypeHandle> + '_ {
    let mut seen = pliron::utils::table::HSet::new();
    let mut pending: Vec<_> = roots.into_iter().filter(|ty| seen.insert(*ty)).collect();
    std::iter::from_fn(move || {
        let ty = pending.pop()?;
        if let Some(children) = type_children(&*ty.deref(ctx)) {
            pending.extend(children.filter(|child| seen.insert(*child)));
        }
        Some(ty)
    })
}

/// Immediate storage types. A forward-declared record has unknown children.
pub(crate) fn type_children(ty: &dyn Type) -> Option<impl Iterator<Item = TypeHandle> + '_> {
    let fields = match ty.downcast_ref::<RecordType>() {
        Some(record) => record.fields.as_ref()?.stored(),
        None => &[],
    };
    let cases = ty
        .downcast_ref::<VariantType>()
        .map_or(&[][..], VariantType::cases);
    let payload = ty
        .downcast_ref::<ValueUnionType>()
        .map(ValueUnionType::variants)
        .or_else(|| ty.downcast_ref::<OptionalType>().map(OptionalType::value))
        .or_else(|| ty.downcast_ref::<ArrayType>().map(ArrayType::element))
        .or_else(|| ty.downcast_ref::<PromiseType>().map(PromiseType::value))
        .or_else(|| ty.downcast_ref::<SlotType>().map(SlotType::value));
    Some(
        fields
            .iter()
            .map(|(_, field)| *field)
            .chain(cases.iter().filter_map(|(_, payload)| *payload))
            .chain(payload)
            .chain(
                ty.downcast_ref::<JsonChoiceType>()
                    .into_iter()
                    .flat_map(|u| u.members.iter().copied()),
            ),
    )
}

use crate::iteration::IterableRecord;

/// Logical record role, preserved when numeric storage is specialized.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordKind {
    Object,
    Callable,
    Tuple,
    Sequence(crate::sequence::Bounds),
    DictionaryEntry,
    Iterable(IterableRecord),
}

impl RecordKind {
    fn name(self) -> std::borrow::Cow<'static, str> {
        match self {
            Self::Sequence(bounds) => {
                return format!("sequence_{}_{}", bounds.required, bounds.rest).into();
            }
            Self::Object => "object",
            Self::Callable => "callable",
            Self::Tuple => "tuple",
            Self::DictionaryEntry => "dict_tuple",
            Self::Iterable(record) => record.record_name(),
        }
        .into()
    }

    fn parse(name: &str) -> Option<Self> {
        if let Some(fields) = name.strip_prefix("sequence_") {
            let (required, rest) = fields.split_once('_')?;
            return Some(Self::Sequence(crate::sequence::Bounds {
                required: required.parse().ok()?,
                rest: rest.parse().ok()?,
            }));
        }
        [
            Self::Object,
            Self::Callable,
            Self::Tuple,
            Self::DictionaryEntry,
        ]
        .into_iter()
        .find(|k| k.name() == name)
        .or_else(|| IterableRecord::from_record_name(name).map(Self::Iterable))
    }
}

/// Check whether a value can retain native storage, treating unknown dialect types conservatively.
pub(crate) fn is_reference(ctx: &Context, ty: TypeHandle) -> bool {
    if let Some(inner) = crate::types::optional_value(ctx, ty) {
        return is_reference(ctx, inner);
    }
    let ty = ty.deref(ctx);
    !ty.is::<pliron::builtin::types::FP64Type>() && !ty.is::<pliron::builtin::types::IntegerType>()
}

/// Field names of a TypeScript tagged result, in WIT case order.
pub const RESULT_TAG: &str = "ok";
pub const RESULT_PAYLOADS: [&str; 2] = ["value", "error"];
pub const VARIANT_TAG: &str = "tag";
pub const VARIANT_PAYLOAD: &str = "val";

/// A closed-shape record, referenced by value of this type.
///
/// Records are nominal and uniqued by name, so recursive shapes can declare an opaque record
/// first and supply its fields in a subsequent [RecordType::get] call.
/// Fields define physical storage order, while allocating operations preserve source evaluation order.
/// A field whose type is a [StaticFunctionType] has no storage.
#[pliron_type(name = "perry.record")]
#[derive(Debug)]
pub struct RecordType {
    name: Identifier,
    fields: Option<RecordFields>,
    closure: Option<Box<Closure>>,
    kind: RecordKind,
}

/// The source binding held by each environment property. A unit slot holds no binding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Closure {
    pub id: u32,
    pub captures: Vec<Option<u32>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordField {
    pub index: usize,
    pub ty: TypeHandle,
}

#[derive(Debug, PartialEq)]
struct RecordFields {
    /// The stored fields, then those without storage.
    all: Box<[(String, TypeHandle)]>,
    stored: usize,
    by_name: Option<Box<[usize]>>,
}

impl RecordFields {
    fn new(ctx: &Context, name: &Identifier, fields: Vec<(String, TypeHandle)>) -> Result<Self> {
        let (known, mut fields): (Vec<_>, Vec<_>) =
            (fields.into_iter()).partition(|&(_, ty)| StaticFunctionType::is(ctx, ty));
        let stored = fields.len();
        fields.extend(known);
        let by_name = if fields.is_sorted_by(|a, b| a.0 < b.0) {
            None
        } else {
            let mut keys: Vec<_> = fields
                .iter()
                .enumerate()
                .map(|(i, (key, _))| (key, i))
                .collect();
            keys.sort_unstable_by_key(|&(key, _)| key);
            for &[(left, _), (right, _)] in keys.array_windows() {
                if left == right {
                    input_err_noloc!(RecordErr::DuplicateField(name.to_string(), left.clone()))?
                }
            }
            Some(keys.into_iter().map(|(_, i)| i).collect())
        };
        Ok(Self {
            all: fields.into_boxed_slice(),
            stored,
            by_name,
        })
    }

    fn stored(&self) -> &[(String, TypeHandle)] {
        self.all.split_at(self.stored).0
    }

    fn lookup(&self, field: &str) -> Option<RecordField> {
        let index = match &self.by_name {
            None => self
                .all
                .binary_search_by(|(name, _)| name.as_str().cmp(field))
                .ok()?,
            Some(indices) => {
                let position = indices
                    .binary_search_by_key(&Some(field), |&i| {
                        self.all.get(i).map(|(name, _)| name.as_str())
                    })
                    .ok()?;
                *indices.get(position)?
            }
        };
        let (_, ty) = self.all.get(index)?;
        Some(RecordField { index, ty: *ty })
    }
}

#[derive(Debug, thiserror::Error)]
enum RecordErr {
    #[error("unknown record kind {0}")]
    UnknownKind(String),
    #[error("record {0} already exists with different fields")]
    Mismatch(String),
    #[error("record {0} has duplicate field {1}")]
    DuplicateField(String, String),
    #[error("record {0} is used before its fields are known")]
    Opaque(String),
    #[error("a variant needs distinct literal tags")]
    InvalidVariant,
}

impl RecordType {
    /// Get or create the record `name`. Supplying `fields` defines an opaque record, and
    /// supplying different fields for an existing definition returns an error.
    pub fn get(
        ctx: &Context,
        name: Identifier,
        fields: Option<Vec<(String, TypeHandle)>>,
    ) -> Result<TypedHandle<Self>> {
        Self::get_kind(ctx, name, fields, RecordKind::Object)
    }

    /// Define or reserve a record, retaining its logical role across layout transformations.
    pub(crate) fn get_kind(
        ctx: &Context,
        name: Identifier,
        fields: Option<Vec<(String, TypeHandle)>>,
        kind: RecordKind,
    ) -> Result<TypedHandle<Self>> {
        let fields = fields
            .map(|fields| RecordFields::new(ctx, &name, fields))
            .transpose()?;
        let handle = Type::instantiate(
            RecordType {
                name,
                fields: None,
                closure: None,
                kind,
            },
            ctx,
        );
        if let Some(fields) = fields {
            // `TypedHandle` has no mutable access, so downcast the untyped handle back.
            let mut record = handle.to_handle().deref_mut(ctx);
            let record = record
                .downcast_mut::<RecordType>()
                .ok_or_else(|| crate::diagnostics::internal("a record handle has another type"))?;
            match &record.fields {
                Some(existing) if *existing != fields || record.kind != kind => {
                    input_err_noloc!(RecordErr::Mismatch(record.name.to_string()))?
                }
                Some(_) => {}
                None => {
                    record.fields = Some(fields);
                    record.kind = kind;
                }
            }
        }
        Ok(handle)
    }

    pub fn closure(&self) -> Option<&Closure> {
        self.closure.as_deref()
    }

    pub fn define_closure(ctx: &Context, ty: TypedHandle<Self>, closure: Closure) -> Result<()> {
        let mut ty = ty.to_handle().deref_mut(ctx);
        let record = ty
            .downcast_mut::<Self>()
            .ok_or_else(|| crate::diagnostics::internal("expected a closure record"))?;
        if record.properties()?.len() != closure.captures.len()
            || record.closure().is_some_and(|prior| prior != &closure)
        {
            input_err_noloc!(RecordErr::Mismatch(record.name.to_string()))?
        }
        record.closure = Some(Box::new(closure));
        Ok(())
    }

    pub fn name(&self) -> &Identifier {
        &self.name
    }

    /// An object, tuple, or dictionary entry whose fields represent user data.
    pub fn data_record(ctx: &Context, ty: TypeHandle) -> Option<TypedHandle<Self>> {
        typed::<Self>(ctx, ty).filter(|r| {
            matches!(
                r.deref(ctx).kind,
                RecordKind::Object
                    | RecordKind::Tuple
                    | RecordKind::Sequence(_)
                    | RecordKind::DictionaryEntry
            )
        })
    }

    pub fn is_tuple(&self) -> bool {
        !matches!(self.kind, RecordKind::Object | RecordKind::Callable)
    }

    pub fn kind(&self) -> RecordKind {
        self.kind
    }

    fn definition(&self) -> Result<&RecordFields> {
        match &self.fields {
            Some(fields) => Ok(fields),
            None => input_err_noloc!(RecordErr::Opaque(self.name.to_string())),
        }
    }

    /// The stored fields.
    pub fn fields(&self) -> Result<&[(String, TypeHandle)]> {
        Ok(self.definition()?.stored())
    }

    /// The stored fields, then those without storage.
    pub fn properties(&self) -> Result<&[(String, TypeHandle)]> {
        Ok(&self.definition()?.all)
    }

    /// A field with or without storage. The index follows [Self::properties].
    pub fn property(&self, name: &str) -> Option<RecordField> {
        self.fields.as_ref()?.lookup(name)
    }

    pub fn tagged_payload(&self, ctx: &Context) -> Option<TypeHandle> {
        let [(tag, name), (val, payload)] = self.fields().ok()? else {
            return None;
        };
        (self.kind == RecordKind::Object
            && tag == "tag"
            && val == "val"
            && name.deref(ctx).is::<StringType>())
        .then_some(*payload)
    }

    /// The index follows declaration order, even when lookup uses a sorted index.
    pub fn field(&self, field: &str) -> Option<RecordField> {
        let fields = self.fields.as_ref()?;
        (fields.lookup(field)).filter(|field| field.index < fields.stored)
    }
}

impl PartialEq for RecordType {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}
impl Eq for RecordType {}
impl std::hash::Hash for RecordType {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
    }
}

impl Verify for RecordType {
    fn verify(&self, _ctx: &Context) -> Result<()> {
        Ok(())
    }
}

dict_key!(RECORDS_IN_PRINTING, "perry_records_in_printing");

/// Returns true when `name` is already being printed further up (a recursive reference).
fn start_printing(state: &printable::State, name: &Identifier) -> bool {
    let mut aux = state.aux_data_mut();
    let active = aux
        .entry(RECORDS_IN_PRINTING.clone())
        .or_insert_with(|| Box::new(Vec::<Identifier>::new()))
        .downcast_mut::<Vec<Identifier>>()
        .expect("record printing state");
    if active.contains(name) {
        true
    } else {
        active.push(name.clone());
        false
    }
}

fn done_printing(state: &printable::State) {
    let mut aux = state.aux_data_mut();
    aux.get_mut(&RECORDS_IN_PRINTING)
        .and_then(|active| active.downcast_mut::<Vec<Identifier>>())
        .expect("record printing state")
        .pop();
}

impl Printable for RecordType {
    fn fmt(
        &self,
        ctx: &Context,
        state: &printable::State,
        f: &mut core::fmt::Formatter<'_>,
    ) -> core::fmt::Result {
        if start_printing(state, &self.name) {
            return write!(f, "<{}>", self.name);
        }
        let result = (|| {
            write!(f, "<{}", self.name)?;
            if !matches!(self.kind, RecordKind::Object | RecordKind::Tuple) {
                write!(f, " {}", self.kind.name())?;
            }
            if let Some(fields) = &self.fields {
                write!(f, " {}", if self.is_tuple() { '[' } else { '{' })?;
                for (index, (name, ty)) in fields.all.iter().enumerate() {
                    if index > 0 {
                        write!(f, ",")?;
                    }
                    if Identifier::is_valid(name) {
                        write!(f, " {name}")?;
                    } else {
                        write!(f, " {}", StringAttr::from(name.clone()).print(ctx, state))?;
                    }
                    write!(f, ": {}", ty.print(ctx, state))?;
                }
                write!(f, " {}", if self.is_tuple() { ']' } else { '}' })?;
            }
            write!(f, ">")
        })();
        done_printing(state);
        result
    }
}

impl Parsable for RecordType {
    type Arg = ();
    type Parsed = TypedHandle<Self>;

    fn parse<'a>(
        state_stream: &mut StateStream<'a>,
        _arg: Self::Arg,
    ) -> ParseResult<'a, Self::Parsed> {
        let field = || {
            spaced(
                Identifier::parser(())
                    .map(String::from)
                    .or(StringAttr::parser(()).map(String::from)),
            )
            .skip(spaced(token(':')))
            .and(spaced(type_parser()))
        };
        let fields = delimited_list_parser('{', '}', ',', field())
            .map(|fields| (fields, false))
            .or(delimited_list_parser('[', ']', ',', field()).map(|fields| (fields, true)));
        let mut parser = between(
            token('<'),
            token('>'),
            spaced((location(), Identifier::parser(())))
                .and(spaced(optional(Identifier::parser(()))))
                .and(spaced(optional(fields))),
        );
        let (((loc, name), kind), fields) = parser.parse_stream(state_stream).into_result()?.0;
        let (fields, tuple) = fields.map_or((None, false), |(fields, tuple)| (Some(fields), tuple));
        let kind = match kind {
            Some(kind) => match RecordKind::parse(kind.as_ref()) {
                Some(kind) => Ok(kind),
                None => input_err_noloc!(RecordErr::UnknownKind(kind.to_string())),
            },
            None => Ok(if tuple {
                RecordKind::Tuple
            } else {
                RecordKind::Object
            }),
        };
        kind.and_then(|kind| RecordType::get_kind(state_stream.state.ctx, name, fields, kind))
            .map_err(|mut error| {
                error.set_loc(loc);
                error
            })
            .into_parse_result()
    }
}

macro_rules! payload_type {
    ($(#[$doc:meta])* $ty:ident($name:literal, $accessor:ident)) => {
        $(#[$doc])*
        #[pliron_type(name = $name, generate_get = true, format = "`<` $payload `>`", verifier = "succ")]
        #[derive(Hash, PartialEq, Eq, Debug)]
        pub struct $ty {
            payload: TypeHandle,
        }

        impl $ty {
            pub fn $accessor(&self) -> TypeHandle {
                self.payload
            }
        }
    };
}

payload_type!(
    /// Storage for one mutable local prior to SSA construction by pliron `mem2reg`.
    SlotType("perry.slot", value)
);
payload_type!(
    /// A dense, growable array of a single element type.
    ArrayType("perry.array", element)
);
payload_type!(
    /// The eventual value of an async call, scoped to its export task.
    PromiseType("perry.promise", value)
);
impl PromiseType {
    pub fn payload(ctx: &Context, ty: TypeHandle) -> Result<TypeHandle> {
        Ok(TypedHandle::<Self>::from_handle(ty, ctx)?
            .deref(ctx)
            .value())
    }
}

/// A value with one or both absence states (`null`, `undefined`). Single-absence references
/// use a null pointer, and values admitting both states reserve a second unboxed sentinel.
#[pliron_type(
    name = "perry.optional",
    format = "`<` $value `,` $absence `>`",
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct OptionalType {
    value: TypeHandle,
    absence: crate::attrs::Absence,
}

impl OptionalType {
    pub fn get(ctx: &Context, value: TypeHandle) -> TypedHandle<Self> {
        Self::get_with(ctx, value, crate::Absence::Undefined)
    }

    pub fn get_with(
        ctx: &Context,
        value: TypeHandle,
        absence: crate::attrs::Absence,
    ) -> TypedHandle<Self> {
        let (value, absence) = match value.deref(ctx).downcast_ref::<Self>() {
            Some(inner) => (inner.value, inner.absence.join(absence)),
            None => (value, absence),
        };
        Type::instantiate(Self { value, absence }, ctx)
    }

    pub(crate) fn value(&self) -> TypeHandle {
        self.value
    }

    pub(crate) fn absence(&self) -> crate::attrs::Absence {
        self.absence
    }
}

#[pliron_type(
    name = "perry.json_literal",
    generate_get = true,
    format = "`<` $text `>`",
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct JsonLiteralType {
    pub text: StringAttr,
}

/// Alternative contracts for a single JSON value, before choosing storage.
#[pliron_type(
    name = "perry.json_choice",
    generate_get = true,
    format = "`<` vec($members, CharSpace(`,`)) `>`",
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct JsonChoiceType {
    pub members: Vec<TypeHandle>,
}

/// A finite union of JavaScript values, using variant storage without exposing tag/val properties.
#[pliron_type(
    name = "perry.value_union",
    generate_get = true,
    format = "`<` $variants `>`"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct ValueUnionType {
    variants: TypeHandle,
}

impl ValueUnionType {
    pub(crate) fn variants(&self) -> TypeHandle {
        self.variants
    }
}

impl Verify for ValueUnionType {
    fn verify(&self, ctx: &Context) -> Result<()> {
        let ty = self.variants.deref(ctx);
        let Some(variants) = ty.downcast_ref::<VariantType>() else {
            return input_err_noloc!(RecordErr::InvalidVariant);
        };
        variants.verify(ctx)?;
        for (tag, payload) in variants.cases() {
            if payload.and_then(|ty| crate::types::value_tag(ctx, ty)) != Some(tag.as_str()) {
                return input_err_noloc!(RecordErr::InvalidVariant);
            }
        }
        Ok(())
    }
}

pub(crate) fn fulfilled(ctx: &Context, mut ty: TypeHandle) -> TypeHandle {
    loop {
        let view = ty.deref(ctx);
        ty = if let Some(optional) = view.downcast_ref::<OptionalType>() {
            optional.value()
        } else if let Some(promise) = view.downcast_ref::<PromiseType>() {
            promise.value()
        } else {
            return ty;
        };
    }
}

/// Promise contents have tracked positions but cannot be mutated through the promise.
/// A JSON object exposes mutable contents without a static field layout.
#[derive(Clone, Copy, Default, Hash, PartialEq, Eq, Debug)]
pub(crate) struct References {
    pub tracked: bool,
    pub exposed: bool,
}

pub(crate) fn references(ctx: &Context, ty: TypeHandle) -> References {
    let ty = crate::present_type(ctx, ty);
    let view = ty.deref(ctx);
    if let Some(union) = view.downcast_ref::<ValueUnionType>() {
        return references(ctx, union.variants());
    }
    if let Some(variant) = view.downcast_ref::<VariantType>() {
        return variant.references;
    }
    if view.is::<PromiseType>() {
        return References {
            exposed: false,
            ..references(ctx, fulfilled(ctx, ty))
        };
    }
    let tracked = view.is::<RecordType>() || view.is::<ArrayType>();
    References {
        tracked,
        exposed: tracked || view.is::<JsonType>(),
    }
}

/// A closed tagged union. Only its active payload owns storage.
#[pliron_type(name = "perry.variant")]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct VariantType {
    cases: Vec<(String, Option<TypeHandle>)>,
    references: References,
}

impl VariantType {
    pub fn get(ctx: &Context, mut cases: Vec<(String, Option<TypeHandle>)>) -> TypedHandle<Self> {
        cases.sort_by(|a, b| a.0.cmp(&b.0));
        let mut refs = References::default();
        for &(_, payload) in &cases {
            if let Some(ty) = payload {
                let child = references(ctx, ty);
                refs.tracked |= child.tracked;
                refs.exposed |= child.exposed;
            }
        }
        Type::instantiate(
            Self {
                cases,
                references: refs,
            },
            ctx,
        )
    }

    pub fn cases(&self) -> &[(String, Option<TypeHandle>)] {
        &self.cases
    }

    /// The case layout shared by tagged variants and JavaScript value unions.
    pub fn of(ctx: &Context, ty: TypeHandle) -> Result<std::cell::Ref<'_, Self>> {
        let variants = ty
            .deref(ctx)
            .downcast_ref::<ValueUnionType>()
            .map_or(ty, |union| union.variants());
        std::cell::Ref::filter_map(variants.deref(ctx), |ty| ty.downcast_ref::<Self>())
            .map_err(|_| pliron::verify_error_noloc!(crate::types::InvalidVariant))
    }

    pub fn payloads(&self) -> impl Iterator<Item = (&str, TypeHandle)> {
        self.cases()
            .iter()
            .filter_map(|(name, ty)| ty.map(|t| (name.as_str(), t)))
    }

    pub fn payload_type(
        &self,
        ctx: &Context,
        tags: Option<&std::collections::HashSet<&str>>,
    ) -> std::result::Result<TypeHandle, crate::join::NoConsensus> {
        let cases = self.cases().iter().map(|(name, ty)| (name.as_str(), *ty));
        crate::types::select_carrier(ctx, tags, cases)
    }

    /// A known tag can have an empty payload.
    pub fn case(&self, tag: &str) -> Option<Option<TypeHandle>> {
        let index = self
            .cases()
            .binary_search_by(|(name, _)| name.as_str().cmp(tag))
            .ok()?;
        self.cases().get(index).map(|(_, payload)| *payload)
    }
}

impl Verify for VariantType {
    fn verify(&self, _: &Context) -> Result<()> {
        if self.cases.is_empty() || self.cases.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            input_err_noloc!(RecordErr::InvalidVariant)?;
        }
        Ok(())
    }
}

impl Printable for VariantType {
    fn fmt(
        &self,
        ctx: &Context,
        state: &printable::State,
        f: &mut core::fmt::Formatter<'_>,
    ) -> core::fmt::Result {
        use pliron::builtin::attributes::StringAttr;
        write!(f, "<")?;
        for (index, (name, payload)) in self.cases.iter().enumerate() {
            if index > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", StringAttr::from(name.as_str()).print(ctx, state))?;
            if let Some(payload) = payload {
                write!(f, ": {}", payload.print(ctx, state))?;
            }
        }
        write!(f, ">")
    }
}

impl Parsable for VariantType {
    type Arg = ();
    type Parsed = TypedHandle<Self>;
    fn parse<'a>(stream: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self::Parsed> {
        use pliron::builtin::attributes::StringAttr;
        let case = spaced(StringAttr::parser(()))
            .and(optional(spaced(token(':')).with(spaced(type_parser()))));
        let cases = delimited_list_parser('<', '>', ',', case)
            .parse_stream(stream)
            .into_result()?
            .0;
        Ok(Self::get(
            stream.state.ctx,
            cases
                .into_iter()
                .map(|(name, ty)| (name.as_str().to_owned(), ty))
                .collect(),
        ))
        .into_parse_result()
    }
}

/// An opaque canonical resource identity. Ownership is checked by the shared descriptor.
#[pliron_type(
    name = "perry.resource",
    generate_get = true,
    format = "`<` $key `>`",
    verifier = "succ"
)]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct ResourceType {
    key: u32,
}
impl ResourceType {
    pub fn key(&self) -> u32 {
        self.key
    }
}
