verus! {
#[verifier::prophetic]
pub open spec fn hit<const N:usize, F:Fn(u32)->Ordering>(rows: Seq<[u32;N]>, cmp:F, i:int) -> bool {
    0 <= i < rows.len() && cmp.ensures((rows[i][0],), Ordering::Equal)
}

#[verifier::prophetic]
pub open spec fn searchable<const N:usize, F:Fn(u32)->Ordering>(rows:Seq<[u32;N]>, cmp:F) -> bool {
    &&& N > 0
    &&& forall |i:int| 0 <= i < rows.len() ==> cmp.requires(((#[trigger] rows[i])[0],))
    &&& forall |i:int,j:int,c:Ordering| #[trigger] hit(rows,cmp,i) && 0 <= j < rows.len()
        && #[trigger] cmp.ensures((rows[j][0],),c) ==> match c {
            Ordering::Equal => i == j,
            Ordering::Less => i < j,
            Ordering::Greater => i > j,
        }
}

pub open spec fn necessary(schema:u32, header:[u32;2]) -> bool {
    schema & UNDEFINED_ALLOWED == 0 && (schema & NULL_ALLOWED != 0 || header[0] != JSON_VALUE || header[1] != 0)
}

proof fn field_roundtrip(base:u32, undefined:bool, null:bool, name:u32, offset:u32, kind:u32, detail:u32)
    requires base & 3 == 0
    ensures ({
        let p = reference(base,undefined,null);
        let wire = row(name,p,offset);
        &&& wire[0] == name && wire[(FIELD_OFFSET / 4) as int] == offset
        &&& wire[(FIELD_SCHEMA / 4) as int] & SCHEMA_MASK == base
        &&& (wire[1] & NULL_ALLOWED != 0) == null
        &&& (wire[1] & UNDEFINED_ALLOWED != 0) == undefined
        &&& crate::Absent::Omitted.allowed(p) == undefined
        &&& crate::Absent::Undefined.allowed(p) == undefined
        &&& crate::Absent::Null.allowed(p) == null
        &&& necessary(wire[1],[kind,detail]) == (!undefined && (null || kind != JSON_VALUE || detail != 0))
    })
{
    let p = reference(base,undefined,null);
    assert(1u32 | 2u32 == 3u32) by(bit_vector);
    assert(p & !3u32 == base && ((p & 1 != 0) == undefined) && ((p & 2 != 0) == null)
        && ((p & 3 != 0) == (undefined || null))) by(bit_vector)
        requires base & 3 == 0, p == ((if undefined {1u32} else {0u32}) | (if null {2u32} else {0u32}) | base);
}
proof fn positions_roundtrip(array:[u32;3], width:u32, b:sequence::Bounds)
    ensures ({
        let h = prefix(array,width,b);
        &&& h[0] == array[0] && h[1] == array[1] && h[2] == array[2]
        &&& positions(&h) == (width,b)
    })
{}
pub open spec fn expected_slot(kind:u32, width:u32, tag:u32) -> Option<Repr> {
    use crate::json::kind as input;
    match (Codec::of(kind), tag) {
        (Codec::Number, input::NUMBER) => Some(Repr::F64),
        (Codec::Boolean, input::BOOLEAN) => Some(Repr::Bool),
        (Codec::String, input::STRING) => Some(Repr::Ref),
        (Codec::Signed, input::NUMBER) if width == 64 => Some(Repr::Integer(Integer::I64)),
        (Codec::Unsigned, input::NUMBER) if width == 64 => Some(Repr::Integer(Integer::U64)),
        _ => None,
    }
}

proof fn codecs(kind:u32, detail:u32)
    ensures
        Repr::storage(LAST_KIND,64) is Some,
        kind > LAST_KIND ==> Repr::storage(kind,detail) is None && Codec::of(kind) is Opaque,
        Codec::of(kind) is Number <==> kind == NUMBER,
        Codec::of(kind) is String <==> kind == STRING,
        Codec::of(kind) is Boolean <==> kind == BOOLEAN,
        Codec::of(kind) is Signed <==> kind == SIGNED_INT,
        Codec::of(kind) is Unsigned <==> kind == UNSIGNED_INT,
        Codec::of(kind) is Value <==> kind == JSON_VALUE,
        Codec::of(kind) is Empty <==> kind == JSON_NEVER,
        Codec::of(kind) is Aggregate <==> matches!(kind, RECORD | ARRAY | JSON_TUPLE | JSON_VARIANT | JSON_DICTIONARY | JSON_VALUE_UNION | JSON_CHOICE),
        Codec::of(kind) is Value || Codec::of(kind) is Aggregate ==> Repr::storage(kind,detail) == Some(if kind == JSON_VALUE_UNION { Repr::VALUE_UNION } else { Repr::Ref }),
        Repr::storage(JSON_NEVER,detail) == Some(sequence::empty_repr(detail)),
{}
}
