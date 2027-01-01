//! The discriminant and cases of closed WIT sums.
use super::*;

type AbiCase = (String, Option<AbiField>);
pub(super) type IndexedCase<'a> = (usize, (&'a str, Option<&'a AbiField>));

#[derive(Clone, Debug, PartialEq)]
pub enum SumLayout {
    Option(AbiField),
    Result([Option<AbiField>; 2]),
    Enum(wit_parser::Int, Box<[String]>),
    Variant(wit_parser::Int, Box<[AbiCase]>),
}

impl SumLayout {
    pub(super) fn case_count(&self) -> usize {
        match self {
            Self::Option(_) | Self::Result(_) => 2,
            Self::Enum(_, names) => names.len(),
            Self::Variant(_, cases) => cases.len(),
        }
    }

    pub(super) fn cases(&self) -> impl Iterator<Item = (&str, Option<&AbiField>)> {
        (0..).map_while(move |index| match (self, index) {
            (Self::Option(_), 0) => Some(("none", None)),
            (Self::Option(ty), 1) => Some(("some", Some(ty))),
            (Self::Result([ok, _]), 0) => Some(("ok", ok.as_ref())),
            (Self::Result([_, err]), 1) => Some(("err", err.as_ref())),
            (Self::Enum(_, names), i) => names.get(i).map(|name| (name.as_str(), None)),
            (Self::Variant(_, cases), i) => {
                cases.get(i).map(|(name, ty)| (name.as_str(), ty.as_ref()))
            }
            _ => None,
        })
    }

    pub(super) fn named_case(&self, name: &str) -> Option<IndexedCase<'_>> {
        self.cases()
            .enumerate()
            .find(|(_, (case, _))| *case == name)
    }

    pub(super) fn discriminant(&self) -> Result<MemKind> {
        use wit_parser::Int;
        let tag = match self {
            Self::Option(_) | Self::Result(_) => Int::U8,
            Self::Variant(tag, _) | Self::Enum(tag, _) => *tag,
        };
        Ok(match tag {
            Int::U8 => MemKind::I32U8,
            Int::U16 => MemKind::I32U16,
            Int::U32 => MemKind::I32,
            Int::U64 => return Err(internal!("WIT discriminant exceeds 32 bits")),
        })
    }
}
