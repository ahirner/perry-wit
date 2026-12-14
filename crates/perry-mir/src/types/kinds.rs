//! MIR value families, builtin names, and reference representations.
use super::{ArrayType, PromiseType, RecordType, ResourceType, ValueUnionType, VariantType};
use perry_abi::builtin::Home;
use pliron::{
    builtin::types::{FP64Type, IntegerType},
    context::Context,
    derive::pliron_type,
    r#type::TypeHandle,
};

macro_rules! value_types {
    (
        opaque { $($(#[$doc:meta])* $variant:ident $($label:literal)? => $ty:ident($name:literal, [$($home:ident),*]) $(=> $descriptor:ident)?;)* }
        internal { $($(#[$internal_doc:meta])* $internal:ident => $internal_name:literal;)* }
        structural { $($family:ident $description:literal => $structure:ident;)* }
    ) => {
        $(
            $(#[$doc])*
            #[pliron_type(name = $name, generate_get = true, format, verifier = "succ")]
            #[derive(Hash, PartialEq, Eq, Debug)]
            pub struct $ty;
        )*
        $(
            $(#[$internal_doc])*
            #[pliron_type(name = $internal_name, generate_get = true, format, verifier = "succ")]
            #[derive(Hash, PartialEq, Eq, Debug)]
            pub struct $internal;
        )*

        /// Language-level value family of a concrete MIR type.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum ValueKind { Number, Boolean, $($variant,)* $($family,)* }

        impl ValueKind {
            pub fn of(ctx: &Context, ty: TypeHandle) -> Option<Self> {
                let ty = ty.deref(ctx);
                if ty.is::<FP64Type>() { return Some(Self::Number); }
                if let Some(integer) = ty.downcast_ref::<IntegerType>() {
                    return match integer.width() {
                        1 => Some(Self::Boolean),
                        64 => Some(Self::BigInt),
                        _ => None,
                    };
                }
                $(if ty.is::<$ty>() { return Some(Self::$variant); })*
                $(if ty.is::<$structure>() { return Some(Self::$family); })*
                None
            }

            pub const fn label(self) -> &'static str {
                match self {
                    Self::Number => "number",
                    Self::Boolean => "boolean",
                    $(Self::$variant => value_types!(@label [$($label)?] [$($home),*]),)*
                    $(Self::$family => $description,)*
                }
            }

            pub fn builtin(name: &str) -> Option<Self> {
                match Home::prototype(name).first()? {
                    $($(Home::$home => Some(Self::$variant),)*)*
                    home if home.wraps_primitive() => Some(Self::Json),
                    _ => None,
                }
            }
        }

        pub(crate) fn opaque_descriptor(ctx: &Context, ty: TypeHandle) -> Option<u32> {
            use perry_abi::layout::descriptor;
            let ty = ty.deref(ctx);
            $(if ty.is::<$ty>() { return Some(value_types!(@descriptor [$($descriptor)?] [$($home),*])); })*
            None
        }

        /// Whether a MIR value has an opaque or structural reference representation.
        pub fn is_reference_type(ctx: &Context, ty: TypeHandle) -> bool {
            let ty = ty.deref(ctx);
            $(ty.is::<$ty>() ||)* $(ty.is::<$structure>() ||)* false
        }

        pub fn builtin_value_type(ctx: &Context, name: &str) -> Option<TypeHandle> {
            match ValueKind::builtin(name)? {
                $(ValueKind::$variant => Some($ty::get(ctx).into()),)*
                _ => None,
            }
        }
    };
    (@label [$label:literal] [$($home:ident),*]) => { $label };
    (@label [] [$home:ident]) => { Home::$home.name() };
    (@descriptor [$kind:ident] [$($home:ident),*]) => { descriptor::$kind };
    (@descriptor [] [$home:ident]) => { Home::$home.descriptor() };
}

value_types! {
    opaque {
        /// An immutable, validated UTF-8 string indexed by Unicode scalar values.
        String "string" => StringType("perry.string", []) => STRING;
        WeakCollection "weak collection" => WeakCollectionType("perry.weak_collection", [WeakMapPrototype, WeakSetPrototype]) => JSON_WEAK_COLLECTION;
        /// Immutable arbitrary-precision signed integer, preserving every WIT s64/u64 value.
        BigInt "bigint" => BigIntType("perry.bigint", []) => JSON_BIGINT;
        /// A `Uint8Array` view `{ length, data }` over bytes in the task region. Views created
        /// with `subarray` share the underlying byte buffer.
        Bytes => BytesType("perry.bytes", [Uint8ArrayPrototype]);

        Int32Array => Int32ArrayType("perry.int32_array", [Int32ArrayPrototype]);

        Url => UrlType("perry.url", [URLPrototype]);

        SearchParams => SearchParamsType("perry.search_params", [URLSearchParamsPrototype]);
        /// A parsed JSON value (`JSON.parse`): a node of the JSON codec's graph, or `undefined`.
        Json "JSON value" => JsonType("perry.json", []) => JSON_VALUE;
        /// A mutable Date object containing epoch milliseconds or NaN.
        Date => DateType("perry.date", [DatePrototype]);
        /// `fs.Stats` of `stat()`: the entry type and size, read through `perry.intrinsic`.
        Stats => StatsType("perry.stats", [StatsPrototype]);
        /// A Fetch `Headers` list.
        Headers => HeadersType("perry.headers", [HeadersPrototype]);
        /// A Fetch `Response`.
        Response => ResponseType("perry.response", [ResponsePrototype]);
        /// A Fetch `Request`.
        Request => RequestType("perry.request", [RequestPrototype]);
        /// A Web `WritableStream` over a console output (`Writable.toWeb(process.stdout)`).
        Writable => WritableType("perry.writable", [WritableStreamPrototype]);
        /// A `WritableStreamDefaultWriter`.
        Writer => WriterType("perry.writer", [WritableStreamDefaultWriterPrototype]);
        /// A `ReadableStream<Uint8Array>` over a WIT `stream<u8>`.
        Readable => ReadableType("perry.readable", [ReadableStreamPrototype]);
        /// A detachable `ArrayBuffer` backing mutable byte views.
        ByteBuffer => ByteBufferType("perry.byte_buffer", [ArrayBufferPrototype]);
        /// An offset and extent over a detachable byte buffer.
        DataView => DataViewType("perry.data_view", [DataViewPrototype]);
        /// A `ReadableStreamBYOBReader`.
        ByobReader => ByobReaderType("perry.byob_reader", [ReadableStreamBYOBReaderPrototype]);
        /// A `ReadableStreamDefaultReader`.
        Reader => ReaderType("perry.reader", [ReadableStreamDefaultReaderPrototype]);
        /// A reader's `{ done, value }`.
        ReadResult => ReadResultType("perry.read_result", [ReadableStreamReadResultPrototype]) => JSON_READ_RESULT;
        /// A `Temporal.Instant`: 16 opaque bytes, little-endian `i128` epoch nanoseconds
        /// (the `perry-time` codec).
        Instant => InstantType("perry.instant", [InstantPrototype]);
        /// A `Temporal.PlainDate`: 16 opaque bytes, an `i32` epoch day and zero nanoseconds.
        PlainDate => PlainDateType("perry.plain_date", [PlainDatePrototype]);
        /// A `Temporal.PlainDateTime`: 16 opaque bytes, an `i32` epoch day and the `u64`
        /// nanosecond of that day.
        PlainDateTime => PlainDateTimeType("perry.plain_date_time", [PlainDateTimePrototype]);
        AbortController => AbortControllerType("perry.abort_controller", [AbortControllerPrototype]);
        AbortSignal => AbortSignalType("perry.abort_signal", [AbortSignalPrototype]);
        /// A caught exception (`catch (e)`): an `Error` object or a boxed thrown value.
        Exception => ExceptionType("perry.exception", [ErrorPrototype]) => EXCEPTION;
        /// A `TextEncoder`: stateless, so every instance is the same static UTF-8 encoder.
        Encoder => EncoderType("perry.encoder", [TextEncoderPrototype]);
        /// Stateful UTF-8 decoder with at most three pending bytes.
        Decoder => DecoderType("perry.decoder", [TextDecoderPrototype]);
        /// Immutable, statically compiled regular expression program.
        Regex => RegexType("perry.regex", [RegExpPrototype]);
    }
    internal {
        /// The uninhabited payload of a call that cannot return or a promise that cannot fulfill.
        NeverType => "perry.never";
        /// A numeric value retaining an exact signed/unsigned 64-bit integer or IEEE double.
        /// Converting a narrower integer into this type explicitly widens its domain.
        NumericType => "perry.numeric";
        /// Read-only outbound WIT byte storage, accepting either UTF-8 strings or mutable bytes.
        ByteInputType => "perry.byte_input";
        /// Canonical result area and argument owners of a suspended host call.
        TransferType => "perry.transfer";
    }
    structural {
        Array "array" => ArrayType;
        Record "record" => RecordType;
        Variant "variant" => VariantType;
        ValueUnion "finite value union" => ValueUnionType;
        Resource "WIT resource" => ResourceType;
        Promise "Promise" => PromiseType;
    }
}
