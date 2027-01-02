//! The two executables share a schema. A request is a line of unsigned
//! integers. Lists have a length prefix and enums have an explicit tag.
use super::data::*;

pub(super) enum Query {
    Admit,
    Validate,
}

pub(super) trait Wire: Sized {
    fn write(&self, out: &mut Vec<usize>);
    fn read(words: &mut impl Iterator<Item = usize>) -> Self;
}

impl Wire for usize {
    fn write(&self, out: &mut Vec<usize>) {
        out.push(*self);
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        words.next().expect("short request")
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

cases!(Sort {
    0 => Bit,
    1 => Record(layout),
    2 => Open,
    3 => Unsupported,
});

cases!(HirOp {
    0 => Use(id),
    1 => Literal(value),
    2 => Object(names),
    3 => Get(name),
    4 => Conditional,
    5 => Bind(id),
    6 => Unsupported,
    7 => OpenScope,
    8 => CloseScope,
});

cases!(MirOp {
    0 => Block(label, args),
    1 => Constant(result, value),
    2 => Alloc(result, operands, order),
    3 => Open(result),
    4 => Box(result, record),
    5 => FieldGet(result, receiver, name),
    6 => CondBr(test, left, right),
    7 => Br(target, arg),
    8 => Return(value),
    9 => Unsupported,
});
