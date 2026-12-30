function elementBigInt<T>(value: T): bigint {
  if (typeof value === "bigint") return value;
  return json_to_element_bigint(primitive(value, "number"));
}

export function typedArrayCall(): never { throw new TypeError("Typed array constructor requires 'new'"); }

function copyTypedArray<S, A>(source: S, result: A): A {
  json_typed_array_set_from(result, source, 0);
  return result;
}

function typedArrayNew<S, O, L, M>(source: S, offset: O, length: L, width: number, make: M) {
  if (!isObject(source)) return make(undefined, 0, toNumber(source));
  if (json_has_brand(source, "ArrayBuffer")) {
    const start = integerOf(offset);
    if (start < 0 || start > 9007199254740991 || start % width !== 0) {
      throw new RangeError("offset is out of bounds");
    }
    return make(source, start, length === undefined ? undefined : toNumber(length));
  }
  if (json_is_typed_array(source)) {
    return copyTypedArray(source, make(undefined, 0, json_typed_array_checked_length(source)));
  }
  const values = sourceValues(source);
  const count = lengthOf(values);
  return written(make(undefined, 0, count), values, count, copyElement, undefined);
}

function typedFrom<T, F, S, M>(source: T, map: F, self: S, make: M) {
  checkFrom(map);
  const values = sourceValues(source);
  const length = lengthOf(values);
  return written(make(length), values, length, map, self);
}

export function typedAt<I>(this: unknown, index: I) {
  const length = checkedTypedLength(this, "%TypedArray%.prototype.at");
  const relative = integerOf(index);
  const position = relative < 0 ? length + relative : relative;
  return position < 0 || position >= length ? undefined : this[position];
}

export function mapUint8Array(this: unknown, map, self) {
  return typedMap(this, map, self, n => bytes_new(n));
}

function typedMap<A, F, S, M>(source: A, callback: F, self: S, make: M) {
  const length = checkedTypedLength(source);
  const map = callable(callback);
  const result = make(length);
  for (let i = 0; i < length; i++) {
    const value = Reflect.apply(map, self, [source[i], i, source]);
    json_property_write(result, i, value, false);
  }
  return result;
}
