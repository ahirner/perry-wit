/// What declares a name in a block between a statement and its function.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Declarer {
    Parameter,
    Caught,
    Function,
    Lexical,
}

/// One declaration of a name.
#[derive(Clone, Copy)]
pub(super) struct Declared {
    pub(super) block: usize,
    pub(super) by: Declarer,
}

impl Declared {
    fn allows(self, replaced: Option<usize>) -> bool {
        match self.by {
            Declarer::Caught => true,
            Declarer::Parameter => replaced.is_none(),
            Declarer::Function => replaced == Some(self.block),
            Declarer::Lexical => false,
        }
    }
}

/// Whether a `var` is allowed next to the declarations of its name, or could take the place of the
/// function in block `replaced`.
pub(super) fn admits_var(declared: &[Declared], replaced: Option<usize>) -> bool {
    for &d in declared {
        if !d.allows(replaced) {
            return false;
        }
    }
    true
}

#[test]
fn a_var_may_redeclare_a_parameter_but_a_block_function_cannot_replace_it() {
    let parameter = Declared {
        block: 0,
        by: Declarer::Parameter,
    };
    let function = Declared {
        block: 1,
        by: Declarer::Function,
    };
    assert!(admits_var(&[parameter], None));
    assert!(admits_var(&[function], Some(1)));
    assert!(!admits_var(&[parameter, function], Some(1)));
}
