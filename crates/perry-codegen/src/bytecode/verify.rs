//! Independent structural and bounds verifier over encoded bytecode (debug/test only).
use super::{CompiledFunction, NO_REG, Recipe, op, res_kind, slot_kind};
use perry_wit_diagnostics::{Diagnostic, Result, bail_internal, ensure_internal};
use std::collections::HashSet;

pub(super) fn verify_module(functions: &[CompiledFunction], recipes: &[Recipe]) -> Result<()> {
    if !cfg!(any(test, debug_assertions)) {
        return Ok(());
    }
    for func in functions {
        verify_function(func, functions, recipes)?;
    }
    Ok(())
}

fn verify_function(
    func: &CompiledFunction,
    functions: &[CompiledFunction],
    recipes: &[Recipe],
) -> Result<()> {
    let code = &func.code;
    let num_refs = usize::from(func.num_refs);
    let num_vals = usize::from(func.num_vals);

    let check_r = |r: u8| -> Result<()> {
        ensure_internal!(
            usize::from(r) < num_refs,
            "bytecode {} ref reg {r} out of bounds ({num_refs})",
            func.symbol
        );
        Ok(())
    };
    let check_v = |v: u8| -> Result<()> {
        ensure_internal!(
            usize::from(v) < num_vals,
            "bytecode {} val reg {v} out of bounds ({num_vals})",
            func.symbol
        );
        Ok(())
    };
    let check_slot = |k: u8, r: u8| -> Result<()> {
        match k {
            slot_kind::REF => check_r(r),
            slot_kind::VAL => check_v(r),
            _ => bail_internal!("invalid slot kind {k}"),
        }
    };

    let mut boundaries: HashSet<usize> = HashSet::new();
    let mut targets: Vec<isize> = Vec::new();
    let mut pc = 0usize;
    let mut switch_cursor = 0usize;

    while pc < code.len() {
        boundaries.insert(pc);
        let opcode = code[pc];
        pc += 1;
        match opcode {
            op::CLEAR_R => {
                ensure_internal!(pc < code.len(), "truncated CLEAR_R");
                let count = usize::from(code[pc]);
                pc += 1;
                ensure_internal!(pc + count <= code.len(), "truncated CLEAR_R regs");
                for &r in &code[pc..pc + count] {
                    check_r(r)?;
                }
                pc += count;
            }
            op::GC_CHECK => {}
            op::CONST_I8 | op::CONST_F64_I8 => {
                ensure_internal!(pc + 2 <= code.len(), "truncated CONST_I8/F64_I8");
                check_v(code[pc])?;
                pc += 2;
            }
            op::CONST_I32 => {
                ensure_internal!(pc + 5 <= code.len(), "truncated CONST_I32");
                check_v(code[pc])?;
                pc += 5;
            }
            op::CONST_64 => {
                ensure_internal!(pc + 9 <= code.len(), "truncated CONST_64");
                check_v(code[pc])?;
                pc += 9;
            }
            op::CONST_R_U8 => {
                ensure_internal!(pc + 2 <= code.len(), "truncated CONST_R_U8");
                check_r(code[pc])?;
                pc += 2;
            }
            op::CONST_R | op::GLOBAL_REF => {
                ensure_internal!(pc + 5 <= code.len(), "truncated CONST_R/GLOBAL_REF");
                check_r(code[pc])?;
                pc += 5;
            }
            op::MOV_R => {
                ensure_internal!(pc + 2 <= code.len(), "truncated MOV_R");
                check_r(code[pc])?;
                check_r(code[pc + 1])?;
                pc += 2;
            }
            op::MOV_V => {
                ensure_internal!(pc + 2 <= code.len(), "truncated MOV_V");
                check_v(code[pc])?;
                check_v(code[pc + 1])?;
                pc += 2;
            }
            op::PCOPY_R => {
                ensure_internal!(pc < code.len(), "truncated PCOPY_R");
                let count = usize::from(code[pc]);
                pc += 1;
                ensure_internal!(pc + count * 2 <= code.len(), "truncated PCOPY_R pairs");
                for &[d, s] in code[pc..pc + count * 2].as_chunks::<2>().0 {
                    check_r(d)?;
                    check_r(s)?;
                }
                pc += count * 2;
            }
            op::PCOPY_V => {
                ensure_internal!(pc < code.len(), "truncated PCOPY_V");
                let count = usize::from(code[pc]);
                pc += 1;
                ensure_internal!(pc + count * 2 <= code.len(), "truncated PCOPY_V pairs");
                for &[d, s] in code[pc..pc + count * 2].as_chunks::<2>().0 {
                    check_v(d)?;
                    check_v(s)?;
                }
                pc += count * 2;
            }
            op::JMP => {
                ensure_internal!(pc + 2 <= code.len(), "truncated JMP");
                let rel = i16::from_le_bytes(code[pc..pc + 2].try_into().unwrap());
                pc += 2;
                targets.push(pc as isize + rel as isize);
            }
            op::JIFZ => {
                ensure_internal!(pc + 3 <= code.len(), "truncated JIFZ");
                check_v(code[pc])?;
                let rel = i16::from_le_bytes(code[pc + 1..pc + 3].try_into().unwrap());
                pc += 3;
                targets.push(pc as isize + rel as isize);
            }
            op::SWITCH => {
                ensure_internal!(pc + 7 <= code.len(), "truncated SWITCH");
                check_v(code[pc])?;
                let case_count = u16::from_le_bytes(code[pc + 1..pc + 3].try_into().unwrap());
                pc += 7;
                let (_, rels) = func
                    .switch_tables
                    .get(switch_cursor)
                    .ok_or_else(|| Diagnostic::internal("missing switch table in verifier"))?;
                ensure_internal!(
                    rels.len() == usize::from(case_count) + 1,
                    "switch table length mismatch"
                );
                for &rel in rels {
                    targets.push(pc as isize + rel as isize);
                }
                switch_cursor += 1;
            }
            op::RET => {
                ensure_internal!(pc < code.len(), "truncated RET");
                let n = usize::from(code[pc]);
                pc += 1;
                ensure_internal!(pc + n * 2 <= code.len(), "truncated RET slots");
                ensure_internal!(
                    n == func.result_kinds.len(),
                    "bytecode {} RET slot count {n} != expected {}",
                    func.symbol,
                    func.result_kinds.len()
                );
                for (&[k, r], &expected_k) in code[pc..pc + n * 2]
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .zip(&func.result_kinds)
                {
                    check_slot(k, r)?;
                    ensure_internal!(
                        k == expected_k,
                        "bytecode {} RET slot kind {k} != expected {expected_k}",
                        func.symbol
                    );
                }
                pc += n * 2;
            }
            op::RETHROW => {
                ensure_internal!(pc < code.len(), "truncated RETHROW");
                check_v(code[pc])?;
                pc += 1;
            }
            op::CALL_BC => {
                ensure_internal!(pc + 3 <= code.len(), "truncated CALL_BC header");
                let callee_id = u16::from_le_bytes(code[pc..pc + 2].try_into().unwrap());
                let callee = functions.get(usize::from(callee_id)).ok_or_else(|| {
                    Diagnostic::internal(format!(
                        "bytecode {} CALL_BC callee id {callee_id} out of bounds ({})",
                        func.symbol,
                        functions.len()
                    ))
                })?;
                pc += 2;
                let n_args = usize::from(code[pc]);
                pc += 1;
                ensure_internal!(pc + n_args * 2 < code.len(), "truncated CALL_BC args");
                ensure_internal!(
                    n_args == callee.params.len(),
                    "bytecode {} CALL_BC {} arg count {n_args} != expected {}",
                    func.symbol,
                    callee.symbol,
                    callee.params.len()
                );
                for (&[k, r], &(expected_k, _)) in code[pc..pc + n_args * 2]
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .zip(&callee.params)
                {
                    check_slot(k, r)?;
                    ensure_internal!(
                        k == expected_k,
                        "bytecode {} CALL_BC {} arg kind {k} != expected {expected_k}",
                        func.symbol,
                        callee.symbol
                    );
                }
                pc += n_args * 2;
                let n_res = usize::from(code[pc]);
                pc += 1;
                ensure_internal!(pc + n_res * 2 < code.len(), "truncated CALL_BC res");
                ensure_internal!(
                    n_res == callee.result_kinds.len(),
                    "bytecode {} CALL_BC {} res count {n_res} != expected {}",
                    func.symbol,
                    callee.symbol,
                    callee.result_kinds.len()
                );
                for (&[k, r], &expected_k) in code[pc..pc + n_res * 2]
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .zip(&callee.result_kinds)
                {
                    check_slot(k, r)?;
                    ensure_internal!(
                        k == expected_k,
                        "bytecode {} CALL_BC {} res kind {k} != expected {expected_k}",
                        func.symbol,
                        callee.symbol
                    );
                }
                pc += n_res * 2;
                let caught = code[pc];
                if caught != NO_REG {
                    check_v(caught)?;
                }
                pc += 1;
            }
            op::RECIPE | op::RECIPE_EXT => {
                let ext = opcode == op::RECIPE_EXT;
                let recipe_id = if ext {
                    ensure_internal!(pc + 2 <= code.len(), "truncated RECIPE_EXT id");
                    let id = u16::from_le_bytes(code[pc..pc + 2].try_into().unwrap());
                    pc += 2;
                    id
                } else {
                    ensure_internal!(pc < code.len(), "truncated RECIPE id");
                    let id = u16::from(code[pc]);
                    pc += 1;
                    id
                };
                let recipe = recipes
                    .get(usize::from(recipe_id))
                    .ok_or_else(|| Diagnostic::internal("bytecode recipe_id out of bounds"))?;
                let n_r = usize::from(recipe.n_refs);
                let n_v = usize::from(recipe.n_vals);
                ensure_internal!(pc + n_r + n_v <= code.len(), "truncated RECIPE args");
                for &r in &code[pc..pc + n_r] {
                    check_r(r)?;
                }
                pc += n_r;
                for &v in &code[pc..pc + n_v] {
                    check_v(v)?;
                }
                pc += n_v;
                if recipe.result_kind != res_kind::VOID {
                    ensure_internal!(pc < code.len(), "truncated RECIPE dst");
                    let dst = code[pc];
                    pc += 1;
                    match recipe.result_kind {
                        res_kind::REF => check_r(dst)?,
                        res_kind::I32 | res_kind::I64 | res_kind::F64 => check_v(dst)?,
                        res_kind::NUMERIC => {
                            check_v(dst)?;
                            check_v(dst + 1)?;
                        }
                        other => bail_internal!("invalid recipe result kind {other}"),
                    }
                }
                if ext {
                    ensure_internal!(pc < code.len(), "truncated RECIPE_EXT caught");
                    let caught = code[pc];
                    if caught != NO_REG {
                        check_v(caught)?;
                    }
                    pc += 1;
                }
            }
            other => bail_internal!("unknown bytecode opcode {other}"),
        }
    }

    for target in targets {
        ensure_internal!(
            target >= 0 && boundaries.contains(&(target as usize)),
            "bytecode {} branch target {target} is not a valid instruction boundary",
            func.symbol
        );
    }
    Ok(())
}
