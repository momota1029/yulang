//! Native execution of the same pure unary word IR as row::Expr.
//! Emit a single loop per large map. No VM values, pointers into a
//! handler or partially computed results cross the call boundary.
use super::row::{Binary, Expr, Instruction};
use cranelift_codegen::ir::{
    AbiParam, InstBuilder, MemFlagsData, UserFuncName, condcodes::IntCC, types::I64,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};

type Kernel = unsafe extern "C" fn(*const i64, *mut i64, usize) -> i64;

pub(super) fn map(expr: &Expr<i64>, input: &[i64], out: &mut [i64]) -> bool {
    if input.is_empty() || input.len() != out.len() || expr.code.len() > 256 {
        return false;
    }
    let Ok(builder) = JITBuilder::with_flags(&[("opt_level", "speed")], default_libcall_names())
    else {
        return false;
    };
    let mut module = JITModule::new(builder);
    let ok = compile(&mut module, expr).is_some_and(|code| {
        // SAFETY: compile uses the native C ABI with two word pointers,
        // a 64-bit length and an i64 result. The loop reads and writes
        // only index 0..len of distinct, equally long, nonempty slices.
        // A failed run can only modify the private output buffer.
        let run = unsafe { std::mem::transmute::<*const u8, Kernel>(code) };
        unsafe { run(input.as_ptr(), out.as_mut_ptr(), input.len()) == 1 }
    });
    // SAFETY: the call completed synchronously. No pointer escapes.
    unsafe { module.free_memory() };
    #[cfg(test)]
    if ok {
        NATIVE.set((true, NATIVE.get().1 + 1));
    }
    ok
}

fn compile(module: &mut JITModule, expr: &Expr<i64>) -> Option<*const u8> {
    let target = module.target_config();
    if target.pointer_type() != I64 {
        return None;
    }
    let mut ctx = module.make_context();
    let sig = &mut ctx.func.signature;
    sig.params.extend([I64; 3].map(AbiParam::new));
    sig.returns.push(AbiParam::new(I64));
    let id = module
        .declare_function("yu_row", Linkage::Local, sig)
        .ok()?;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    let mut state = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut state);
    let start = f.create_block();
    let body = f.create_block();
    let retry = f.create_block();
    let done = f.create_block();
    f.append_block_params_for_function_params(start);
    f.append_block_param(body, I64);
    f.switch_to_block(start);
    let &[src, dst, len] = f.block_params(start) else {
        return None;
    };
    let zero = f.ins().iconst(I64, 0);
    f.ins().jump(body, &[zero.into()]);
    f.switch_to_block(body);
    let i = f.block_params(body)[0];
    let offset = f.ins().ishl_imm_u(i, 3);
    let addr = f.ins().iadd(src, offset);
    let x = f.ins().load(I64, MemFlagsData::new(), addr, 0);
    let mut stack = Vec::new();
    for &instr in &expr.code {
        let v = match instr {
            Instruction::Load(0) => x,
            Instruction::Load(_) => return None,
            Instruction::Literal(k) => f.ins().iconst(I64, k),
            Instruction::Apply(op) => {
                let y = stack.pop()?;
                let x = stack.pop()?;
                let (z, overflow) = match op {
                    Binary::Add => f.ins().sadd_overflow(x, y),
                    Binary::Sub => f.ins().ssub_overflow(x, y),
                    Binary::Mul => f.ins().smul_overflow(x, y),
                };
                let next = f.create_block();
                f.ins().brif(overflow, retry, &[], next, &[]);
                f.switch_to_block(next);
                z
            }
        };
        stack.push(v);
    }
    let [value] = stack[..] else { return None };
    let addr = f.ins().iadd(dst, offset);
    f.ins().store(MemFlagsData::new(), value, addr, 0);
    let next = f.ins().iadd_imm_s(i, 1);
    let more = f.ins().icmp(IntCC::UnsignedLessThan, next, len);
    f.ins().brif(more, body, &[next.into()], done, &[]);
    f.switch_to_block(retry);
    f.ins().return_(&[zero]);
    f.switch_to_block(done);
    let one = f.ins().iconst(I64, 1);
    f.ins().return_(&[one]);
    f.seal_all_blocks();
    f.finalize(target);
    module.define_function(id, &mut ctx).ok()?;
    module.finalize_definitions().ok()?;
    Some(module.get_finalized_function(id))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_loop_handles_subtraction_negative_inputs_and_overflow() {
        use Instruction::*;
        let e = Expr::test(vec![
            Load(0),
            Literal(3),
            Apply(Binary::Sub),
            Load(0),
            Apply(Binary::Mul),
            Literal(1),
            Apply(Binary::Add),
        ]);
        let mut out = [0; 3];
        assert!(map(&e, &[-2, 0, 4], &mut out));
        assert_eq!(out, [11, 1, 5]);
        for last in [i64::MIN, i64::MAX] {
            assert!(!map(&e, &[0, 1, last], &mut out));
        }
        assert!(!map(&e, &[2, 3], &mut out));
    }
}

// Test-only control for comparing the three paths on the same script.
#[cfg(test)]
thread_local! {
    static NATIVE: std::cell::Cell<(bool,usize)> = const { std::cell::Cell::new((true,0)) };
}

#[cfg(test)]
impl super::Step {
    pub(crate) fn test_map_backend<T>(enable: bool, run: impl FnOnce() -> T) -> (T, usize) {
        let previous = NATIVE.replace((enable, 0));
        let result = run();
        let (_, count) = NATIVE.replace(previous);
        (result, count)
    }
}

pub(super) fn enabled() -> bool {
    #[cfg(test)]
    {
        NATIVE.get().0
    }
    #[cfg(not(test))]
    {
        true
    }
}
