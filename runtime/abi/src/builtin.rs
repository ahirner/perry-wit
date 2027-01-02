//! Intrinsic objects shared by property lookup, boxing and the prototype registry.

use crate::collections::IteratorView;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Global,
    Host,
    Internal,
}

macro_rules! objects {
    (namespaces { $($binding:literal => $object:ident;)* } $(
        $scope:ident $name:literal $(| $alias:literal)* => $proto:ident $(: $parent:ident)?
        $(, $statics:ident $(: $base:ident)?)? $([$tag:ident])? $(= $descriptor:ident)?;
    )*) => {
        /// The object that owns a built-in member.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Home {
            Global,
            TemporalNow,
            $($object,)*
            $($proto, $($statics,)?)*
        }

        impl Home {
            pub const ALL: &[Self] = &[
                Self::Global, Self::TemporalNow, $(Self::$object,)* $(Self::$proto, $(Self::$statics,)?)*
            ];

            pub const NAMESPACES: &[Self] = &[$(Self::$object,)*];

            pub fn namespace(name: &str) -> Option<Self> {
                match name {
                    $($binding => Some(Self::$object),)*
                    _ => None,
                }
            }

            #[inline(always)]
            pub const fn name(self) -> &'static str {
                match self {
                    Self::Global => "",
                    Self::TemporalNow => "Temporal.Now",
                    $(Self::$object => $binding,)*
                    $(Self::$proto $(| Self::$statics)? => $name,)*
                }
            }

            const fn scope(self) -> Scope {
                match self {
                    Self::Global $(| Self::$object)* => Scope::Global,
                    Self::TemporalNow => Scope::Internal,
                    $(Self::$proto $(| Self::$statics)? => Scope::$scope,)*
                }
            }

            /// Instance lookup and the runtime traverse the same inheritance edges.
            pub fn prototype_parent(name: &[u8]) -> Option<&'static str> {
                // Share one comparison across all class names in the guest.
                #[inline(never)]
                fn named(name: &[u8], class: &str) -> bool {
                    name == class.as_bytes()
                }
                $($(
                    if named(name, $name) {
                        return Some(Self::$parent.name());
                    }
                )?)*
                let base = Self::ErrorPrototype.name();
                (name != base.as_bytes() && crate::layout::exception::error_statuses(name).is_some()).then_some(base)
            }

            /// A view without a dedicated layout stores its class name beside the payload.
            pub const fn descriptor(self) -> u32 {
                match self {
                    $($(Self::$proto => crate::layout::descriptor::$descriptor,)?)*
                    _ => crate::layout::descriptor::JSON_OPAQUE,
                }
            }

            #[inline(always)]
            pub fn view_brand(code: u32) -> &'static str {
                use crate::layout::descriptor;
                match code {
                    $($(descriptor::$descriptor => Self::$proto.name(),)?)*
                    descriptor::ARRAY | descriptor::JSON_TUPLE => Self::ArrayPrototype.name(),
                    _ => IteratorView::from_descriptor(code)
                        .map_or(Self::ObjectPrototype.name(), IteratorView::brand),
                }
            }

            pub const fn tagged(self) -> bool {
                match self {
                    $(Self::$object => true,)*
                    $($(Self::$proto => objects!(@tag $tag),)?)*
                    _ => false,
                }
            }

            pub fn class(name: &str) -> Option<Self> {
                match name {
                    $($name $(| $alias)* => Some(Self::$proto),)*
                    _ => None,
                }
            }

            pub fn prototype(name: &str) -> &'static [Self] {
                Self::class(name)
                    .or_else(|| IteratorView::from_name(name).map(IteratorView::home))
                    .map_or(&[], Self::chain)
            }

            pub const fn chain(self) -> &'static [Self] {
                match self {
                    $(Self::$proto => &[Self::$proto, $(Self::$parent,)?],)*
                    $($(Self::$statics => &[Self::$statics, $(Self::$base,)?],)?)*
                    Self::TemporalNow => &[Self::TemporalNow],
                    Self::Global => &[Self::Global],
                    $(Self::$object => &[Self::$object],)*
                }
            }

            pub fn statics(name: &str) -> &'static [Self] {
                if let Some(object) = Self::namespace(name) {
                    return object.chain();
                }
                if name == Self::TemporalNow.name() {
                    return Self::TemporalNow.chain();
                }
                match Self::prototype(name).first() {
                    $($(Some(Self::$proto) => Self::$statics.chain(),)?)*
                    _ => &[],
                }
            }

            pub const fn is_static(self) -> bool {
                matches!(self, Self::TemporalNow $(| Self::$object)* $($(| Self::$statics)?)*)
            }
        }
    };
    (@tag tag) => { true };
}

objects! {
    namespaces {
        "Math" => Math;
        "JSON" => Json;
        "Reflect" => Reflect;
    }
    Global "Object" => ObjectPrototype, ObjectConstructor;
    Global "Function" => FunctionPrototype: ObjectPrototype;
    Global "Array" => ArrayPrototype, ArrayConstructor;
    Global "String" => StringPrototype: ObjectPrototype, StringConstructor;
    Global "Number" => NumberPrototype: ObjectPrototype, NumberConstructor;
    Global "Boolean" => BooleanPrototype: ObjectPrototype;
    Global "BigInt" => BigIntPrototype;
    Global "Symbol" => SymbolPrototype [tag];
    Global "Date" => DatePrototype, DateConstructor = JSON_DATE;
    Global "RegExp" => RegExpPrototype = JSON_REGEX;
    Global "Promise" => PromisePrototype, PromiseConstructor [tag] = JSON_PROMISE;
    Global "Error" | "TypeError" | "RangeError" | "ReferenceError" | "SyntaxError" => ErrorPrototype, ErrorConstructor;
    Global "Map" | "ReadonlyMap" => MapPrototype, MapConstructor [tag] = JSON_MAP;
    Global "Set" | "ReadonlySet" => SetPrototype [tag] = JSON_SET;
    Global "WeakMap" => WeakMapPrototype [tag];
    Global "WeakSet" => WeakSetPrototype [tag];
    Global "WeakRef" => WeakRefPrototype [tag];
    Global "FinalizationRegistry" => FinalizationRegistryPrototype [tag];
    Global "Uint8Array" => Uint8ArrayPrototype: TypedArrayPrototype, Uint8ArrayConstructor: TypedArrayConstructor = JSON_BYTES;
    Global "Uint8ClampedArray" => Uint8ClampedArrayPrototype: TypedArrayPrototype, Uint8ClampedArrayConstructor: TypedArrayConstructor = JSON_UINT8_CLAMPED_ARRAY;
    Global "Int8Array" => Int8ArrayPrototype: TypedArrayPrototype, Int8ArrayConstructor: TypedArrayConstructor = JSON_INT8_ARRAY;
    Global "Uint16Array" => Uint16ArrayPrototype: TypedArrayPrototype, Uint16ArrayConstructor: TypedArrayConstructor = JSON_UINT16_ARRAY;
    Global "Int16Array" => Int16ArrayPrototype: TypedArrayPrototype, Int16ArrayConstructor: TypedArrayConstructor = JSON_INT16_ARRAY;
    Global "Uint32Array" => Uint32ArrayPrototype: TypedArrayPrototype, Uint32ArrayConstructor: TypedArrayConstructor = JSON_UINT32_ARRAY;
    Global "Int32Array" => Int32ArrayPrototype: TypedArrayPrototype, Int32ArrayConstructor: TypedArrayConstructor = JSON_INT32_ARRAY;
    Global "Float16Array" => Float16ArrayPrototype: TypedArrayPrototype, Float16ArrayConstructor: TypedArrayConstructor = JSON_FLOAT16_ARRAY;
    Global "Float32Array" => Float32ArrayPrototype: TypedArrayPrototype, Float32ArrayConstructor: TypedArrayConstructor = JSON_FLOAT32_ARRAY;
    Global "Float64Array" => Float64ArrayPrototype: TypedArrayPrototype, Float64ArrayConstructor: TypedArrayConstructor = JSON_FLOAT64_ARRAY;
    Global "BigInt64Array" => BigInt64ArrayPrototype: TypedArrayPrototype, BigInt64ArrayConstructor: TypedArrayConstructor = JSON_BIGINT64_ARRAY;
    Global "BigUint64Array" => BigUint64ArrayPrototype: TypedArrayPrototype, BigUint64ArrayConstructor: TypedArrayConstructor = JSON_BIGUINT64_ARRAY;
    Global "ArrayBuffer" => ArrayBufferPrototype, ArrayBufferConstructor [tag] = JSON_BUFFER;
    Global "DataView" => DataViewPrototype [tag] = JSON_DATA_VIEW;
    Internal "%TypedArray%" => TypedArrayPrototype, TypedArrayConstructor;
    Global "Iterator" => IteratorPrototype, IteratorConstructor [tag];
    Internal "%AsyncIterator%" => AsyncIteratorPrototype;
    Internal "Generator" => GeneratorPrototype: IteratorPrototype [tag];
    Internal "AsyncGenerator" => AsyncGeneratorPrototype: AsyncIteratorPrototype [tag];
    Internal "%AsyncFunction%" => AsyncFunctionPrototype: FunctionPrototype [tag];
    Internal "%GeneratorFunction%" => GeneratorFunctionPrototype: FunctionPrototype [tag];
    Internal "%AsyncGeneratorFunction%" => AsyncGeneratorFunctionPrototype: FunctionPrototype [tag];
    Internal "Array Iterator" => ArrayIteratorPrototype: IteratorPrototype [tag];
    Internal "String Iterator" => StringIteratorPrototype: IteratorPrototype [tag];
    Internal "Map Iterator" => MapIteratorPrototype: IteratorPrototype [tag];
    Internal "Set Iterator" => SetIteratorPrototype: IteratorPrototype [tag];
    Internal "Stats" | "fs.Stats" => StatsPrototype;
    Internal "ReadableStreamReadResult" => ReadableStreamReadResultPrototype;
    Host "Temporal.Instant" => InstantPrototype, InstantConstructor;
    Host "Temporal.PlainDate" => PlainDatePrototype, PlainDateConstructor;
    Host "Temporal.PlainDateTime" => PlainDateTimePrototype, PlainDateTimeConstructor;
    Host "TextEncoder" => TextEncoderPrototype [tag];
    Host "TextDecoder" => TextDecoderPrototype [tag];
    Global "URL" => URLPrototype [tag];
    Host "URLSearchParams" => URLSearchParamsPrototype [tag];
    Host "AbortController" => AbortControllerPrototype [tag];
    Host "AbortSignal" => AbortSignalPrototype [tag];
    Host "Headers" => HeadersPrototype [tag];
    Host "Request" => RequestPrototype [tag];
    Host "Response" => ResponsePrototype [tag];
    Host "WritableStream" => WritableStreamPrototype [tag];
    Host "WritableStreamDefaultWriter" => WritableStreamDefaultWriterPrototype [tag];
    Host "ReadableStream" => ReadableStreamPrototype [tag];
    Host "ReadableStreamDefaultReader" => ReadableStreamDefaultReaderPrototype [tag];
    Host "ReadableStreamBYOBReader" => ReadableStreamBYOBReaderPrototype [tag];
}

impl Home {
    pub const fn wraps_primitive(self) -> bool {
        matches!(
            self,
            Self::StringPrototype | Self::NumberPrototype | Self::BooleanPrototype
        )
    }

    pub const fn global(self) -> bool {
        matches!(self.scope(), Scope::Global)
    }

    pub fn exposed(name: &str) -> bool {
        Self::prototype(name).first().is_some_and(|home| {
            !matches!(home.scope(), Scope::Internal)
                && (name == home.name() || *home == Self::ErrorPrototype)
        })
    }
}
