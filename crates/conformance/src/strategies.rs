//! Pure `proptest` input-domain strategies for conformance contracts.
use crate::{
    execution::FactLimits,
    program::{Binary, Condition, Math, Number, Text},
};
use proptest::prelude::*;

/// Command programs that print what `node:path` derives from lists of up to four segments drawn
/// from separators, dot segments and names with and without extensions.
pub(crate) fn path_programs() -> BoxedStrategy<crate::registry::Case> {
    const SEGMENTS: [&str; 14] = [
        "", ".", "..", "...", "a", "bc", ".d", "e.", "f.g", "/", "//", "h/", "/i", "j.k.l",
    ];
    let list = prop::collection::vec(prop::sample::select(&SEGMENTS[..]), 0..5);
    prop::collection::vec(list, 1..9)
        .prop_map(|lists| {
            // The segments hold no quotes or backslashes, so each is its own JSON string.
            let inputs = lists
                .iter()
                .map(|list| {
                    let items: Vec<String> = list.iter().map(|s| format!("\"{s}\"")).collect();
                    format!("[{}]", items.join(","))
                })
                .collect::<Vec<_>>()
                .join(",");
            crate::registry::Case::command(PATH_PROGRAM.replace("@INPUTS@", &inputs))
        })
        .boxed()
}

const PATH_PROGRAM: &str = r#"import path from "node:path";
const inputs: string[][] = JSON.parse('[@INPUTS@]');
for (const parts of inputs) {
  const whole = parts.join("/");
  const parsed = path.parse(whole);
  console.log(JSON.stringify([path.join(...parts), path.normalize(whole), path.dirname(whole),
    path.basename(whole), path.basename(whole, ".g"), path.extname(whole), path.isAbsolute(whole),
    parsed, path.format(parsed), path.toNamespacedPath(whole)]));
}
"#;

pub(crate) fn fact_limits() -> impl Strategy<Value = FactLimits> {
    prop_oneof![
        Just(FactLimits::Default),
        Just(FactLimits::Summarized),
        Just(FactLimits::Narrow),
    ]
}

pub(crate) fn numbers(depth: u32) -> BoxedStrategy<Number> {
    let leaf = prop_oneof![
        Just(Number::Input),
        Just(Number::NegativeZero),
        prop::sample::select(vec![0, 1, -1, 31, 4294967295]).prop_map(Number::Integer),
        (-1024i64..=1024).prop_map(Number::Integer),
    ]
    .boxed();
    if depth == 0 {
        return leaf;
    }
    let child = numbers(depth - 1);
    let text = texts(depth - 1);
    let condition = conditions(depth - 1);
    prop_oneof![
        4 => leaf,
        3 => (prop::sample::select(vec![Binary::Add, Binary::Sub, Binary::Mul, Binary::Div, Binary::Rem]), child.clone(), child.clone()).prop_map(|(op,a,b)| Number::Binary(op,Box::new(a),Box::new(b))),
        1 => bitwise(child.clone()),
        1 => (condition, child.clone(), child.clone()).prop_map(|(c,a,b)| Number::Choose(Box::new(c),Box::new(a),Box::new(b))),
        1 => child.clone().prop_map(|v| Number::Mark(Box::new(v))),
        1 => (child.clone(),child.clone(),child.clone(),0u8..3).prop_map(|(a,b,c,i)| Number::Array(Box::new(a),Box::new(b),Box::new(c),i)),
        1 => (child.clone(),child.clone()).prop_map(|(a,b)| Number::Field(Box::new(a),Box::new(b))),
        1 => text.clone().prop_map(|v| Number::Length(Box::new(v))),
        1 => child.clone().prop_map(|v| Number::Call(Box::new(v))),
        1 => child.clone().prop_map(|v| Number::TypedJson(Box::new(v))),
        1 => (child.clone(), child.clone()).prop_map(|(a,b)| Number::ByteAlias(Box::new(a), Box::new(b))),
        1 => (child.clone(), 0u8..8).prop_map(|(v,n)| Number::ClosedLoop(Box::new(v), n)),
        1 => child.clone().prop_map(|v| Number::Handled(Box::new(v))),
        1 => (prop::sample::select(vec![Math::Floor,Math::Ceil,Math::Trunc,Math::Abs,Math::Round]),child.clone()).prop_map(|(op,v)| Number::Math(op,Box::new(v))),
        1 => (text.clone(),text.clone(),child.clone()).prop_map(|(a,b,c)| Number::IndexOf(Box::new(a),Box::new(b),Box::new(c))),
        1 => child.clone().prop_map(|v| Number::DateTime(Box::new(v))),
        1 => (child.clone(),child.clone(),child.clone(),0u8..3).prop_map(|(a,b,c,i)| Number::ByteGet(Box::new(a),Box::new(b),Box::new(c),i)),
        1 => (text.clone(),child.clone(),child).prop_map(|(a,b,c)| Number::EncodedLength(Box::new(a),Box::new(b),Box::new(c))),
        1 => text.clone().prop_map(|v| Number::JsonLength(Box::new(v))),
        1 => text.prop_map(|v| Number::JsonStoredLength(Box::new(v))),
    ].boxed()
}

pub(crate) fn bitwise(number: BoxedStrategy<Number>) -> BoxedStrategy<Number> {
    prop_oneof![
        (
            prop::sample::select(vec![
                Binary::BitAnd,
                Binary::BitOr,
                Binary::BitXor,
                Binary::Shl,
                Binary::Shr,
                Binary::UShr
            ]),
            number.clone(),
            number.clone(),
        )
            .prop_map(|(op, a, b)| Number::Binary(op, Box::new(a), Box::new(b))),
        number
            .clone()
            .prop_map(|value| Number::BitNot(Box::new(value))),
        (number.clone(), number).prop_map(|(a, b)| Number::Imul(Box::new(a), Box::new(b))),
    ]
    .boxed()
}

pub(crate) fn conditions(depth: u32) -> BoxedStrategy<Condition> {
    let literal = any::<bool>().prop_map(Condition::Literal);
    if depth == 0 {
        return literal.boxed();
    }
    let number = numbers(depth - 1);
    let child = conditions(depth - 1);
    prop_oneof![
        literal.boxed(),
        (number.clone(), number.clone())
            .prop_map(|(a, b)| Condition::Less(Box::new(a), Box::new(b)))
            .boxed(),
        (number.clone(), number)
            .prop_map(|(a, b)| Condition::Equal(Box::new(a), Box::new(b)))
            .boxed(),
        (child.clone(), child.clone())
            .prop_map(|(a, b)| Condition::And(Box::new(a), Box::new(b)))
            .boxed(),
        (child.clone(), child.clone())
            .prop_map(|(a, b)| Condition::Or(Box::new(a), Box::new(b)))
            .boxed(),
        child.prop_map(|c| Condition::Not(Box::new(c))).boxed(),
    ]
    .boxed()
}

pub(crate) fn texts(depth: u32) -> BoxedStrategy<Text> {
    let leaf = prop::sample::select(vec!["", "a", "  abc  ", "é漢", "é", "a\0b", "\n\t"])
        .prop_map(|s| Text::Literal(s.into()))
        .boxed();
    if depth == 0 {
        return leaf;
    }
    let child = texts(depth - 1);
    prop_oneof![
        leaf,
        (child.clone(), child.clone())
            .prop_map(|(a, b)| Text::Concat(Box::new(a), Box::new(b)))
            .boxed(),
        (conditions(depth - 1), child.clone(), child.clone())
            .prop_map(|(c, a, b)| Text::Choose(Box::new(c), Box::new(a), Box::new(b)))
            .boxed(),
        child.clone().prop_map(|v| Text::Lower(Box::new(v))).boxed(),
        child.clone().prop_map(|v| Text::Upper(Box::new(v))).boxed(),
        (child.clone(), numbers(depth - 1))
            .prop_map(|(v, i)| Text::CharAt(Box::new(v), Box::new(i)))
            .boxed(),
        (child, -3i8..=3, -3i8..=3)
            .prop_map(|(v, a, b)| Text::Slice(Box::new(v), a, b))
            .boxed(),
    ]
    .boxed()
}
