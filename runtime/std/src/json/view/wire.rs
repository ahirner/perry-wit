//! WIT projections borrow a live graph and initialize private native storage.
use super::*;
use perry_rt_sys::conversion::{self, Cell, Cursor, Data, Key, Node, Scalar, Shape};

struct Member {
    root: bool,
    desc: u32,
    value: Json,
}

struct Slot {
    raw: d::NativeValue,
    repr: d::Repr,
}

impl Member {
    fn schema(&self) -> Json {
        node(self.desc & d::SCHEMA_MASK as u32)
    }

    fn data(&self) -> Data {
        let v = self.value;
        if v.is_null() {
            return Data::Missing;
        }
        if let Some(len) = array_length(v) {
            return Data::Array(len);
        }
        if let Some(x) = json_number(v) {
            return Data::Atom(Scalar::Number, x.as_f64().to_bits());
        }
        match tag(v) {
            NULL => Data::Null,
            ABSENT => Data::Missing,
            UNDEFINED => Data::Undefined,
            BOOLEAN => Data::Atom(Scalar::Boolean, u64::from(std_json_truthy(v))),
            STRING => Data::Atom(Scalar::Text, u64::from(address(v))),
            OBJECT => Data::Object,
            VIEW if native_schema(v, &[d::RECORD, d::JSON_VARIANT]).is_some() => Data::Object,
            BIGINT => Data::Atom(Scalar::BigInt, unsafe { word(v, 8) } as u64),
            VIEW if native_schema(v, &[d::JSON_BYTES]).is_some() => {
                Data::Atom(Scalar::Bytes, unsafe { word(v, 8) } as u64)
            }
            _ => Data::Other,
        }
    }
}

impl Cursor for Member {
    type Built = Slot;

    fn inspect(&self) -> Node {
        let s = self.schema();
        let data = self.data();
        // SAFETY: descriptors are compiler-owned. Both header words precede the child table.
        let (kind, detail) = unsafe { (word(s, 0), word(s, 4)) };
        let shape = match kind {
            d::BOOLEAN => Shape::Atom(Scalar::Boolean),
            d::NUMBER | d::JSON_NUMERIC => Shape::Atom(Scalar::Number),
            d::STRING => Shape::Atom(Scalar::Text),
            d::JSON_BIGINT => Shape::Atom(Scalar::BigInt),
            d::JSON_BYTES => Shape::Atom(Scalar::Bytes),
            d::RECORD => Shape::Record,
            d::ARRAY => Shape::List,
            d::JSON_TUPLE => Shape::Tuple,
            d::JSON_VARIANT => Shape::Variant,
            _ => Shape::Unsupported,
        };

        let reply = if kind == d::JSON_VARIANT && detail == 2 && is_result(s, detail) {
            let status = if matches!(data, Data::Object) {
                let flag = unsafe { std_json_field(self.value, keys::OK.node()) };
                (tag(flag) == BOOLEAN).then(|| std_json_truthy(flag) != 0)
            } else {
                None
            };
            // SAFETY: status cases are ordered by name, err before ok.
            let has = |i| unsafe { word(field_descriptor(s, i), 4) != 0 };
            Some(conversion::Reply {
                returned: self.root,
                status,
                value: has(1),
                error: has(0),
            })
        } else {
            None
        };
        Node {
            reply,
            shape,
            optional: self.desc & d::ABSENCE_MASK != 0,
            data,
            width: detail,
        }
    }

    fn label(&self) -> u32 {
        let v = unsafe { std_json_field(self.value, keys::TAG.node()) };
        address(v)
    }

    fn case(&self, name: u32, i: u32) -> Option<bool> {
        let name = node(name);
        if tag(name) != STRING {
            return None;
        }
        // SAFETY: the label is a string and i is within the variant table.
        unsafe {
            let case = field_descriptor(self.schema(), i);
            (bytes(pointer(case, 0)) == string_bytes(name)).then(|| word(case, 4) != 0)
        }
    }

    fn child(&self, key: Key) -> Self {
        let s = self.schema();
        // SAFETY: convert supplies only positions in the declared record, tuple or case.
        unsafe {
            let (desc, value) = match key {
                Key::Field(i) => {
                    let f = field_descriptor(s, i);
                    (word(f, 4), std_json_field(self.value, pointer(f, 0)))
                }
                Key::Item(i) => {
                    static NUMBER: [u32; 2] = [d::NUMBER, 0];
                    let item = match word(s, 0) {
                        d::JSON_BYTES => NUMBER.as_ptr() as u32,
                        d::ARRAY => word(s, 4),
                        _ => word(field_descriptor(s, i), 4),
                    };
                    (item, own_element(self.value, i).unwrap_or(null_mut()))
                }
                Key::Returned => (word(field_descriptor(s, 1), 4), self.value),
                Key::Success => (
                    word(field_descriptor(s, 1), 4),
                    std_json_field(self.value, keys::VALUE.node()),
                ),
                Key::Failure => (
                    word(field_descriptor(s, 0), 4),
                    std_json_field(self.value, keys::ERROR.node()),
                ),
                Key::Payload(i) => (
                    word(field_descriptor(s, i), 4),
                    std_json_field(self.value, keys::VAL.node()),
                ),
            };
            Self {
                root: false,
                desc,
                value,
            }
        }
    }

    fn start(&self, h: Cell, len: u32) -> Slot {
        let s = self.schema();
        // SAFETY: each layout comes from the same descriptor as the checked header.
        unsafe {
            let (_, repr) = d::header(self.desc);
            let bits = match h {
                Cell::None => {
                    let missing = if d::Absent::Null.allowed(self.desc) {
                        d::Absent::Null
                    } else {
                        d::Absent::Undefined
                    };
                    return Slot {
                        raw: d::NativeValue {
                            bits: missing.bits(repr).expect("optional slot").payload(),
                            tag: missing.tag(),
                        },
                        repr,
                    };
                }
                Cell::Bits(x) => x,
                Cell::Record | Cell::Tuple => {
                    let metadata = field_descriptor(s, word(s, 4));
                    u64::from(address(allocate_native(
                        word(metadata, 0),
                        pointer(metadata, 4),
                    )))
                }
                Cell::List if word(s, 0) == d::JSON_BYTES => {
                    u64::from(address(crate::bytes::std_bytes_new(f64::from(len))))
                }
                Cell::List => {
                    let kind = array::Elements::decode(word(s, 8));
                    u64::from(address(perry_rt_sys::empty_array(len, kind)))
                }
                Cell::Case(a) => {
                    let metadata = field_descriptor(s, word(s, 4));
                    let v = allocate_native(variant::RETAINED_SIZE, pointer(metadata, 0));
                    set_word(
                        v,
                        variant::TAG as usize,
                        word(field_descriptor(s, a.index), 0),
                    );
                    u64::from(address(v))
                }
            };
            Slot {
                raw: d::NativeValue::word(bits),
                repr,
            }
        }
    }

    fn store(&self, dst: &mut Slot, i: u32, value: Slot) {
        let s = self.schema();
        let origin = node(dst.raw.bits as u32);
        let kind = value.repr.elements();
        // SAFETY: the result is fresh, each position is written once in order.
        unsafe {
            let at = match word(s, 0) {
                d::JSON_BYTES => {
                    return Elements::bytes(origin).set(i, f64::from_bits(value.raw.bits));
                }
                d::ARRAY => {
                    let list = &mut *origin.cast::<array::Header>();
                    list.len = i + 1;
                    list.data.add(i as usize * kind.words()).cast()
                }
                d::JSON_VARIANT => {
                    if value.repr == d::Repr::Ref {
                        set_word(origin, variant::OWNER as usize, value.raw.bits as u32);
                    }
                    origin.add(variant::VALUE as usize)
                }
                _ => slot_address(origin, s, i),
            };
            value.raw.write(at, kind);
        }
    }
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn std_wit_result(desc: u32, value: Json, out: *mut d::NativeValue) {
    match conversion::convert(&Member {
        root: true,
        desc,
        value,
    }) {
        Ok(slot) => unsafe { out.write_unaligned(slot.raw) },
        Err(_) => perry_rt_sys::raise_static!(TYPE_ERROR, "Invalid WIT result"),
    }
}
