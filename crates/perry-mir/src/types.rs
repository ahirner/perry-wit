//! Types of the `perry` dialect.
use crate::{Absence, join::Monotone};
use perry_abi::layout::{descriptor::Absent, numeric::Integer};
use pliron::builtin::types::{IntegerType, Signedness};
mod carrier;
pub use carrier::Carrier;
pub(crate) use carrier::payload_layouts;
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
        Some(record) => record.fields.as_deref()?,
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
            .chain(payload),
    )
}

use crate::iteration::IterableRecord;

/// Logical record role, preserved when numeric storage is specialized.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordKind {
    Object,
    Callable,
    Tuple,
    DictionaryEntry,
    Iterable(IterableRecord),
}

impl RecordKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::Object => "object",
            Self::Callable => "callable",
            Self::Tuple => "tuple",
            Self::DictionaryEntry => "dict_tuple",
            Self::Iterable(record) => record.record_name(),
        }
    }

    fn parse(name: &str) -> Option<Self> {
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
    !ty.is::<pliron::builtin::types::FP64Type>()
        && !ty.is::<pliron::builtin::types::IntegerType>()
        && !ty.is::<NumericType>()
}

/// Field names of a TypeScript tagged result, in WIT case order.
pub const RESULT_TAG: &str = "ok";
pub const RESULT_PAYLOADS: [&str; 2] = ["value", "error"];

type Fields = std::sync::Arc<[(String, TypeHandle)]>;

/// A closed-shape record, referenced by value of this type.
///
/// Records are nominal and uniqued by name, so recursive shapes can declare an opaque record
/// first and supply its fields in a subsequent [RecordType::get] call.
/// Fields define physical storage order, while allocating operations preserve source evaluation order.
#[pliron_type(name = "perry.record")]
#[derive(Debug)]
pub struct RecordType {
    name: Identifier,
    fields: Option<Fields>,
    kind: RecordKind,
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
        Self::get_kind(ctx, name, fields.map(Into::into), RecordKind::Object)
    }

    /// Define or reserve a record, retaining its logical role across layout transformations.
    pub fn get_kind(
        ctx: &Context,
        name: Identifier,
        fields: Option<Fields>,
        kind: RecordKind,
    ) -> Result<TypedHandle<Self>> {
        if let Some(fields) = &fields
            && !fields.is_sorted_by(|a, b| a.0 < b.0)
        {
            let mut names = pliron::utils::table::HSet::with_capacity(fields.len());
            for (field, _) in fields.iter() {
                if !names.insert(field.as_str()) {
                    input_err_noloc!(RecordErr::DuplicateField(
                        name.to_string(),
                        field.to_string()
                    ))?
                }
            }
        }
        let handle = Type::instantiate(
            RecordType {
                name,
                fields: None,
                kind,
            },
            ctx,
        );
        if let Some(fields) = fields {
            // `TypedHandle` has no mutable access, so downcast the untyped handle back.
            let mut record = handle.to_handle().deref_mut(ctx);
            let record = record
                .downcast_mut::<RecordType>()
                .expect("the handle was instantiated from a RecordType just above");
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

    pub fn name(&self) -> &Identifier {
        &self.name
    }

    /// An object, tuple, or dictionary entry whose fields represent user data.
    pub fn data_record(ctx: &Context, ty: TypeHandle) -> Option<TypedHandle<Self>> {
        typed::<Self>(ctx, ty).filter(|r| {
            matches!(
                r.deref(ctx).kind,
                RecordKind::Object | RecordKind::Tuple | RecordKind::DictionaryEntry
            )
        })
    }

    pub fn is_tuple(&self) -> bool {
        !matches!(self.kind, RecordKind::Object | RecordKind::Callable)
    }

    pub fn kind(&self) -> RecordKind {
        self.kind
    }

    pub fn fields(&self) -> Result<&[(String, TypeHandle)]> {
        match &self.fields {
            Some(fields) => Ok(fields),
            None => input_err_noloc!(RecordErr::Opaque(self.name.to_string())),
        }
    }

    /// Index and type of `field`, if the record is defined and has it.
    pub fn field(&self, field: &str) -> Option<(usize, TypeHandle)> {
        self.fields
            .as_ref()?
            .iter()
            .enumerate()
            .find(|(_, (name, _))| name == field)
            .map(|(index, (_, ty))| (index, *ty))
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
                for (index, (name, ty)) in fields.iter().enumerate() {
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
        kind.and_then(|kind| {
            RecordType::get_kind(state_stream.state.ctx, name, fields.map(Into::into), kind)
        })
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
    absence: crate::Absence,
}

impl OptionalType {
    pub fn get(ctx: &Context, value: TypeHandle) -> TypedHandle<Self> {
        Self::get_with(ctx, value, crate::Absence::Undefined)
    }

    pub fn get_with(
        ctx: &Context,
        value: TypeHandle,
        absence: crate::Absence,
    ) -> TypedHandle<Self> {
        let (value, absence) = match optional_parts(ctx, value) {
            Some((inner, states)) => (inner, states.join(absence)),
            None => (value, absence),
        };
        Type::instantiate(Self { value, absence }, ctx)
    }

    pub fn value(&self) -> TypeHandle {
        self.value
    }

    pub fn absence(&self) -> crate::Absence {
        self.absence
    }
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
    pub fn variants(&self) -> TypeHandle {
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
            if payload.and_then(|ty| value_tag(ctx, ty)) != Some(tag.as_str()) {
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
    let mut result = References::default();
    let mut pending: smallvec::SmallVec<[(TypeHandle, bool); 4]> = smallvec::smallvec![(ty, false)];
    let mut visited = pliron::utils::table::SmallSet::<_, 4>::new();
    while let Some((ty, promised)) = pending.pop() {
        let ty = present_type(ctx, ty);
        let view = ty.deref(ctx);
        if let Some(union) = view.downcast_ref::<ValueUnionType>() {
            pending.push((union.variants(), promised));
        } else if let Some(variant) = view.downcast_ref::<VariantType>() {
            if visited.insert((ty, promised)) {
                pending.extend(
                    variant
                        .cases()
                        .iter()
                        .filter_map(|(_, p)| p.map(|x| (x, promised))),
                );
            }
        } else if let Some(promise) = view.downcast_ref::<PromiseType>() {
            pending.push((promise.value(), true));
        } else {
            let tracked = view.is::<RecordType>() || view.is::<ArrayType>();
            result.tracked |= tracked;
            result.exposed |= !promised && (tracked || view.is::<JsonType>());
        }
        if result.tracked && result.exposed {
            break;
        }
    }
    result
}

/// A closed tagged union. Only its active payload owns storage.
#[pliron_type(name = "perry.variant")]
#[derive(Hash, PartialEq, Eq, Debug)]
pub struct VariantType {
    labels: Labels,
    cases: Vec<(String, Option<TypeHandle>)>,
}

#[derive(Clone, Copy, Hash, PartialEq, Eq, Debug)]
pub enum Labels {
    Named,
    Status,
}

impl VariantType {
    pub fn get(
        ctx: &Context,
        labels: Labels,
        mut cases: Vec<(String, Option<TypeHandle>)>,
    ) -> TypedHandle<Self> {
        cases.sort_by(|a, b| a.0.cmp(&b.0));
        Type::instantiate(Self { labels, cases }, ctx)
    }

    pub fn labels(&self) -> Labels {
        self.labels
    }

    pub fn cases(&self) -> &[(String, Option<TypeHandle>)] {
        &self.cases
    }
}

impl Verify for VariantType {
    fn verify(&self, _: &Context) -> Result<()> {
        if self.cases.is_empty()
            || self.cases.windows(2).any(|pair| pair[0].0 == pair[1].0)
            || self.labels == Labels::Status
                && self
                    .cases
                    .iter()
                    .any(|(s, _)| !matches!(s.as_str(), "ok" | "err"))
        {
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
        if self.labels == Labels::Status {
            write!(f, "?")?;
        }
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
        let status = optional(spaced(token('?')))
            .parse_stream(stream)
            .into_result()?
            .0;
        let case = spaced(StringAttr::parser(()))
            .and(optional(spaced(token(':')).with(spaced(type_parser()))));
        let cases = delimited_list_parser('<', '>', ',', case)
            .parse_stream(stream)
            .into_result()?
            .0;
        Ok(Self::get(
            stream.state.ctx,
            if status.is_some() {
                Labels::Status
            } else {
                Labels::Named
            },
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

/// Numeric uses of signless indices are signed. Predicates have no numeric domain.
pub fn integer_domain(ctx: &Context, ty: TypeHandle) -> Option<Integer> {
    let ty = ty.deref(ctx);
    let integer = ty.downcast_ref::<IntegerType>()?;
    Integer::new(integer.width(), !integer.is_unsigned())
}

pub fn integer_type(ctx: &Context, domain: Integer) -> TypedHandle<IntegerType> {
    let sign = if domain.signed() {
        Signedness::Signed
    } else {
        Signedness::Unsigned
    };
    IntegerType::get(ctx, domain.bits(), sign)
}

/// A void result carries only `undefined`.
pub fn void_type(ctx: &Context) -> TypeHandle {
    OptionalType::get(ctx, crate::NeverType::get(ctx).into()).into()
}

/// The `T` of an optional type, if `ty` is one.
pub fn optional_value(ctx: &Context, ty: TypeHandle) -> Option<TypeHandle> {
    optional_parts(ctx, ty).map(|(value, _)| value)
}

/// The payload of an optional type, or `ty` when it has no absence states.
pub fn present_type(ctx: &Context, ty: TypeHandle) -> TypeHandle {
    Carrier::of(ctx, ty).present
}

/// The absence states (`null`, `undefined` or both) of an optional type, if `ty` is one.
pub fn absence(ctx: &Context, ty: TypeHandle) -> Option<Absence> {
    Carrier::of(ctx, ty).absent
}

/// Whether `ty` accepts an absent property or an explicit `undefined` value.
pub fn admits_undefined(ctx: &Context, ty: TypeHandle) -> bool {
    absence(ctx, ty).is_some_and(|states| states.admits(Absent::Undefined))
}

/// Whether a field write can change property presence or insertion order.
pub fn field_order_may_change(ctx: &Context, ty: TypeHandle) -> bool {
    let carrier = Carrier::of(ctx, ty);
    carrier
        .absent
        .is_some_and(|states| states.admits(Absent::Undefined))
        || carrier.present.deref(ctx).is::<crate::JsonType>()
}

/// The value type and absence states of an optional type, in one lookup.
pub fn optional_parts(ctx: &Context, ty: TypeHandle) -> Option<(TypeHandle, Absence)> {
    crate::typed::<OptionalType>(ctx, ty).map(|optional| {
        let optional = optional.deref(ctx);
        (optional.value, optional.absence)
    })
}

impl Carrier<TypeHandle> {
    pub(crate) fn of(ctx: &Context, ty: TypeHandle) -> Self {
        let (present, absent) =
            optional_parts(ctx, ty).map_or((ty, None), |(inner, states)| (inner, Some(states)));
        Self { present, absent }
    }
}

/// The case layout shared by tagged variants and JavaScript value unions.
pub fn variant_layout(ctx: &Context, ty: TypeHandle) -> Result<std::cell::Ref<'_, VariantType>> {
    let variants = ty
        .deref(ctx)
        .downcast_ref::<crate::ValueUnionType>()
        .map_or(ty, |union| union.variants());
    std::cell::Ref::filter_map(variants.deref(ctx), |ty| ty.downcast_ref::<VariantType>())
        .map_err(|_| pliron::verify_error_noloc!(InvalidVariant))
}

pub fn value_tag(ctx: &Context, ty: TypeHandle) -> Option<&'static str> {
    let kind = ValueKind::of(ctx, ty)?;
    let class = kind.class()?;
    let supported = match kind {
        ValueKind::Record => {
            ty.deref(ctx).downcast_ref::<crate::RecordType>()?.kind() == crate::RecordKind::Object
        }
        ValueKind::Bytes => true,
        _ => class.constant_truth().is_none() && crate::integer_domain(ctx, ty).is_none(),
    };
    supported.then_some(class.type_of().name())
}

#[derive(Debug, thiserror::Error)]
#[error("variant operation has an invalid tag or payload type")]
pub(crate) struct InvalidVariant;
