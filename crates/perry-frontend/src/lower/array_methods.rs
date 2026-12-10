//! Array element access, mutation and iteration.
use super::*;
use crate::lower::control_flow::{ArrayOutput, Holes, Input, Span};
use perry_mir::ArrayAtOp;

mod index;
mod loops;
