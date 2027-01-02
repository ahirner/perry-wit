//! The two executables share a schema. A request is a line of unsigned
//! integers and so is its reply. Lists have a length prefix and enums have an
//! explicit tag.
use super::data::*;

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

impl<T: Wire> Wire for Box<T> {
    fn write(&self, out: &mut Vec<usize>) {
        (**self).write(out);
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        Self::new(T::read(words))
    }
}

impl<T: Wire> Wire for Option<T> {
    fn write(&self, out: &mut Vec<usize>) {
        out.push(usize::from(self.is_some()));
        if let Some(item) = self {
            item.write(out);
        }
    }

    fn read(words: &mut impl Iterator<Item = usize>) -> Self {
        bool::read(words).then(|| T::read(words))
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

record!(Constant { local, function });
record!(SourceModule {
    functions,
    constants
});
record!(TargetModule {
    functions,
    constants,
    unbound_exports
});
record!(Handler { binding, body });
record!(Slot { name, value });
record!(Edge { label, args });
record!(Argument { id, held });
record!(Operand { name, kind });
record!(Answer {
    operator,
    operands,
    kind,
    captures
});
record!(Contract { kind, captures });
record!(Facts {
    inputs,
    answers,
    carried
});
record!(Hir {
    exports,
    converted,
    symbol,
    captures,
    params,
    private,
    body
});
record!(Mir {
    instance,
    exports,
    captures,
    result,
    symbol,
    linkage,
    args,
    facts,
    private,
    body
});

cases!(Linkage {
    0 => Export,
    1 => Internal,
});

cases!(Held {
    0 => Environment,
    1 => Parameter(position),
});

cases!(Leaf {
    0 => Undefined,
    1 => Null,
    2 => Bit(value),
    3 => Number(bits),
    4 => Text(name),
    5 => BigInt(name),
    6 => Record(layout, reference),
    7 => Object(reference),
    8 => Function(code),
    9 => Anonymous,
});

cases!(Kind {
    0 => Undefined,
    1 => Null,
    2 => Boolean,
    3 => Number,
    4 => Text,
    5 => BigInt,
    6 => Record(layout),
    7 => AnyRecord,
    8 => Function(code),
    9 => Bare(code, identity),
});

cases!(Relation {
    0 => Less,
    1 => LessEqual,
    2 => Greater,
    3 => GreaterEqual,
});

cases!(Operator {
    0 => Truthy,
    1 => Not,
    2 => Nullish,
    3 => Equal,
    4 => Compare(relation),
    5 => New(shape),
    6 => Get(name),
    7 => Set(name),
    8 => Closure(code),
    9 => Apply,
    10 => Call(code),
    11 => Named(name),
    12 => Cell(variable),
    13 => Ready,
    14 => Read,
    15 => Write,
    16 => Initialize,
});

cases!(Header {
    0 => Resuming,
    1 => Slot(position),
});

cases!(Block {
    0 => End,
    1 => Let(id, value, rest),
    2 => Evaluate(value, rest),
    3 => If(test, then, other, rest),
    4 => Return(value),
    5 => Unsupported,
    6 => Loop(entry, iteration),
    7 => Repeat(values),
});

cases!(Expr {
    0 => Local(id),
    1 => Atom(leaf),
    2 => Function(code),
    3 => Operate(operator, operands),
    4 => Assign(id, value),
    5 => Let(id, value, body),
    6 => Conditional(test, then, other),
    7 => Cell(declaration, initial),
    8 => Throw(value),
    9 => Unsupported,
    10 => Invoke(operands, handler),
    11 => Carried(position),
});

cases!(Fields {
    0 => End,
    1 => Field(name, value, rest),
});

cases!(MirOp {
    0 => Block(label, params),
    1 => Atom(result, leaf),
    2 => Function(result, code),
    3 => Copy(result, value),
    4 => Row(result, slots),
    5 => Project(result, row, name),
    6 => Environment(result, function),
    7 => Operate(result, operator, row),
    14 => Invoke(result, code, row, instance, handler),
    8 => CondBr(test, then, other),
    9 => Br(edge),
    10 => Return(value),
    11 => Throw(value),
    12 => Cell(result, variable, initial),
    13 => Unsupported,
    15 => Header(id, input),
    16 => Backedge(values),
});

cases!(Scope {
    0 => Every,
    1 => Typed,
});

cases!(Judgment {
    0 => UnsupportedSource,
    1 => NotCompiled,
    2 => NotExported,
    3 => UnsupportedTarget,
    4 => OutOfBudget,
    5 => Different(instance),
    6 => Proven(scope, operators),
});

record!(Report { outcomes, linked });
