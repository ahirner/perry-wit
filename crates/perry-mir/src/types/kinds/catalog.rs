macro_rules! catalog {
    ($consumer:ident $(, $($extra:tt)*)?) => {
        $consumer! {
    opaque {
        /// An immutable, validated UTF-8 string indexed by Unicode scalar values.
        String "string" => StringType("perry.string", []) => STRING;
        WeakCollection "weak collection" => WeakCollectionType("perry.weak_collection", [WeakMapPrototype, WeakSetPrototype]) => JSON_WEAK_COLLECTION;
        WeakRef => WeakRefType("perry.weak_ref", [WeakRefPrototype]);
        /// Immutable arbitrary-precision signed integer, preserving every WIT s64/u64 value.
        BigInt "bigint" => BigIntType("perry.bigint", []) => JSON_BIGINT;
        /// A `Uint8Array` view `{ length, data }` over bytes in the task region. Views created
        /// with `subarray` share the underlying byte buffer.
        Bytes => BytesType("perry.bytes", [Uint8ArrayPrototype]);

        Uint8ClampedArray => Uint8ClampedArrayType("perry.uint8_clamped_array", [Uint8ClampedArrayPrototype]) [Uint8Clamped, Uint8ClampedArrayNew, Uint8ClampedArrayRange];
        Int8Array => Int8ArrayType("perry.int8_array", [Int8ArrayPrototype]) [Int8, Int8ArrayNew, Int8ArrayRange];
        Uint16Array => Uint16ArrayType("perry.uint16_array", [Uint16ArrayPrototype]) [Uint16, Uint16ArrayNew, Uint16ArrayRange];
        Int16Array => Int16ArrayType("perry.int16_array", [Int16ArrayPrototype]) [Int16, Int16ArrayNew, Int16ArrayRange];
        Uint32Array => Uint32ArrayType("perry.uint32_array", [Uint32ArrayPrototype]) [Uint32, Uint32ArrayNew, Uint32ArrayRange];
        Int32Array => Int32ArrayType("perry.int32_array", [Int32ArrayPrototype]) [Int32, Int32ArrayNew, Int32ArrayRange];
        Float16Array => Float16ArrayType("perry.float16_array", [Float16ArrayPrototype]) [Float16, Float16ArrayNew, Float16ArrayRange];
        Float32Array => Float32ArrayType("perry.float32_array", [Float32ArrayPrototype]) [Float32, Float32ArrayNew, Float32ArrayRange];
        Float64Array => Float64ArrayType("perry.float64_array", [Float64ArrayPrototype]) [Float64, Float64ArrayNew, Float64ArrayRange];
        BigInt64Array => BigInt64ArrayType("perry.bigint64_array", [BigInt64ArrayPrototype]) [BigInt64, BigInt64ArrayNew, BigInt64ArrayRange];
        BigUint64Array => BigUint64ArrayType("perry.biguint64_array", [BigUint64ArrayPrototype]) [BigUint64, BigUint64ArrayNew, BigUint64ArrayRange];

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
    $($($extra)*)?
        }
    };
}

pub(crate) use catalog;

macro_rules! kinds {
    (
        opaque { $($(#[$doc:meta])* $variant:ident $($label:literal)? => $ty:ident($name:literal, [$($home:ident),*]) $(=> $descriptor:ident)? $([$element:ident, $create:ident, $range:ident])?;)* }
        internal $internal:tt
        structural { $($family:ident $description:literal => $structure:ident;)* }
    ) => {
        /// Language-level value family of a concrete MIR type.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum ValueKind { Number, Boolean, Callable, $($variant,)* $($family,)* }

        pub enum ViewKind { Uint8, $($($element,)?)* }

        impl ValueKind {
            #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.element()))]
            pub(crate) fn element(self) -> Option<ViewKind> {
                match self {
                    Self::Bytes => Some(ViewKind::Uint8),
                    $($(Self::$variant => Some(ViewKind::$element),)?)*
                    _ => None,
                }
            }
        }
    }
}

catalog!(kinds);

/// Only immutable values may keep their identity through structuredClone.
pub enum CloneMethod {
    Retain,
    Array,
    Record,
    View(ViewKind),
    Date,
    Regex,
    Graph,
}

impl ValueKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures copies_with(self, out)))]
    pub fn clone_method(self) -> CloneMethod {
        match self {
            Self::Array => CloneMethod::Array,
            Self::Record => CloneMethod::Record,
            Self::Date => CloneMethod::Date,
            Self::Regex => CloneMethod::Regex,
            _ if self.scalar().is_some() => CloneMethod::Retain,
            _ => match self.element() {
                Some(element) => CloneMethod::View(element),
                None => CloneMethod::Graph,
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.class()))]
    pub fn class(self) -> Option<crate::ValueClass> {
        use crate::ValueClass as T;
        match self {
            Self::Number => Some(T::Number),
            Self::Boolean => Some(T::Boolean),
            Self::BigInt => Some(T::BigInt),
            Self::String => Some(T::String),
            Self::Callable => Some(T::Function),
            Self::Json | Self::Exception | Self::ValueUnion => None,
            _ => Some(T::Object),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open), verus_spec(returns self.scalar()))]
    pub fn scalar(self) -> Option<Self> {
        match self.class() {
            Some(class) if class.constant_truth().is_none() => Some(self),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(returns self.class() is Some && !(self is Record || self is Callable)))]
    pub fn converts_natively(self) -> bool {
        self.class().is_some() && !matches!(self, Self::Record | Self::Callable)
    }

    pub fn is_temporal(self) -> bool {
        matches!(self, Self::Instant | Self::PlainDate | Self::PlainDateTime)
    }
}
