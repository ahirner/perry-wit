//! The two executables share a schema. A request is a line of unsigned
//! integers and so is its reply. Lists have a length prefix and enums have an
//! explicit tag.
use super::data::*;

pub(super) enum Query {
    Admit,
    Validate,
}

pub(super) trait Wire: Sized {
    fn write(&self, out: &mut Vec<usize>);
    fn read(words: &mut impl Iterator<Item = usize>) -> Self;
}

pub(super) fn line(words: &[usize]) -> String {
    words
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

impl Wire for usize {
    fn write(&self, out: &mut Vec<usize>) {
        out.push(*self);
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        words.next().expect("short request")
    }
}

impl Wire for u64 {
    fn write(&self, out: &mut Vec<usize>) {
        out.push(usize::try_from(*self).expect("64-bit host"));
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        usize::read(words) as u64
    }
}

impl Wire for bool {
    fn write(&self, out: &mut Vec<usize>) {
        out.push(usize::from(*self));
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        match usize::read(words) {
            0 => false,
            1 => true,
            _ => panic!("invalid Boolean"),
        }
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn write(&self, out: &mut Vec<usize>) {
        out.push(self.len());
        for item in self {
            item.write(out);
        }
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        let len = usize::read(words);
        (0..len).map(|_| T::read(words)).collect()
    }
}

macro_rules! record {
    ($name:ident { $($field:ident),* }) => {
        impl Wire for $name {
            fn write(&self, out: &mut Vec<usize>) {
                $(self.$field.write(out);)*
            }

            fn read(words: &mut impl Iterator<Item = usize>) -> Self {
                Self { $($field: Wire::read(words)),* }
            }
        }
    }
}

macro_rules! cases {
    (@read $words:ident $field:ident) => { Wire::read($words) };
    ($name:ident { $($tag:literal => $case:ident $(($($field:ident),*))?),* $(,)? }) => {
        impl Wire for $name {
            fn write(&self, out: &mut Vec<usize>) {
                match self {
                    $(Self::$case $(($($field),*))? => {
                        out.push($tag);
                        $($($field.write(out);)*)?
                    }),*
                }
            }

            fn read(words: &mut impl Iterator<Item = usize>) -> Self {
                match usize::read(words) {
                    $($tag => Self::$case $(($(cases!(@read words $field)),*))?,)*
                    _ => panic!(concat!("invalid ", stringify!($name), " tag")),
                }
            }
        }
    }
}

record!(Def { id, ty });
record!(Slot { name, ty });
record!(Hir {
    symbol,
    params,
    body
});
record!(Mir {
    symbol,
    linkage,
    parameters,
    inputs,
    output,
    entry,
    args,
    layouts,
    body
});

cases!(Query {
    0 => Admit,
    1 => Validate,
});

cases!(Linkage {
    0 => Export,
    1 => Internal,
});

cases!(Scalar {
    0 => Bit,
    1 => Opaque,
});

cases!(Literal {
    0 => Bit(value),
    1 => Number(bits),
    2 => Named(name),
});

cases!(Relation {
    0 => Equal,
    1 => Less,
    2 => LessEqual,
    3 => Greater,
    4 => GreaterEqual,
});

cases!(Operator {
    0 => Compare(relation),
    1 => Truthy,
    2 => Named(name, result),
});

cases!(Sort {
    0 => Bit,
    1 => Opaque,
    2 => Record(layout),
    3 => Unsupported,
});

cases!(HirOp {
    0 => Use(id),
    1 => Literal(value),
    2 => Object(names),
    3 => Get(name),
    4 => Operate(operator),
    5 => Then,
    6 => Else,
    7 => Conditional,
    8 => Bind(id),
    9 => Unsupported,
});

cases!(MirOp {
    0 => Block(label, args),
    1 => Constant(result, value),
    2 => Alloc(result, operands, order),
    3 => Open(result),
    4 => View(result, value),
    5 => FieldGet(result, receiver, name),
    6 => Operate(result, operator, operand),
    7 => CondBr(test, left, right),
    8 => Br(target, arg),
    9 => Return(value),
    10 => Unsupported,
});

cases!(Verdict {
    0 => Rejected,
    1 => Proven,
    2 => ProvenExcept(operators),
});
