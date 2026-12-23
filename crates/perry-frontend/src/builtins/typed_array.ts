function elementBigInt<T>(value: T): bigint {
  if (typeof value === "bigint") return value;
  return json_to_element_bigint(primitive(value, "number"));
}

export function typedArrayCall(): never { throw new TypeError("Typed array constructor requires 'new'"); }

function typedArrayNew(source, offset, length, make) {
  if (representedAs<number>(source)) return make(undefined, 0, source);
  if (!isObject(source)) return make(undefined, 0, toNumber(source));
  if (source instanceof ArrayBuffer) {
    return make(source, numberOr(offset, 0), length === undefined ? undefined : toNumber(length));
  }
  if (json_is_typed_array(source)) {
    const result = make(undefined, 0, json_typed_array_checked_length(source));
    json_typed_array_set_from(result, source, 0);
    return result;
  }
  const values = representedAs<number[]>(source) || representedAs<bigint[]>(source) ? source : sourceValues(source);
  const count = lengthOf(values);
  return written(make(undefined, 0, count), values, count, undefined, undefined);
}

function typedFrom(source, map, self, make) {
  checkFrom(map);
  const values = sourceValues(source);
  const length = lengthOf(values);
  return written(make(length), values, length, map, self);
}

export function typedAt(this: unknown, index) {
  const length = checkedTypedLength(this, "%TypedArray%.prototype.at");
  const relative = integerOf(index);
  const position = relative < 0 ? length + relative : relative;
  return position < 0 || position >= length ? undefined : this[position];
}
