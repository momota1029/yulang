//! Compile the caller and the pure inner tail call as a single function.
//! The accumulator stays in a block parameter until the final store.
use super::*;

pub(in super::super) fn reduce(
    module: &mut JITModule,
    p: &Program,
    constants: &[V],
    id: u32,
    op: Arithmetic,
    kernel: &Kernel,
) -> Option<FuncId> {
    let target = module.target_config();
    if target.pointer_type() != I64 {
        return None;
    }
    let mut ctx = module.make_context();
    let sig = &mut ctx.func.signature;
    sig.params.extend([AbiParam::new(I64); 4]);
    sig.returns.push(AbiParam::new(I64));
    let function = module
        .declare_function("yu_range_calls", Linkage::Local, sig)
        .ok()?;
    ctx.func.name = UserFuncName::user(0, function.as_u32());
    let mut context = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut context);
    let entry = f.create_block();
    let outer = f.create_block();
    let fail = f.create_block();
    let done = f.create_block();
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let &[bank, first, len, start] = f.block_params(entry) else {
        return None;
    };
    let mut values = emit::Values::new(kernel);
    emit::Phase::Entry(bank).emit(&mut f, fail, kernel, &mut values)?;

    let zero = f.ins().iconst(I64, 0);
    let fuel = f.ins().iconst(I64, 1 << 22);
    let pos = f.append_block_param(outer, I64);
    let seed = f.append_block_param(outer, I64);
    let remaining = f.append_block_param(outer, I64);
    f.ins()
        .jump(outer, &[zero.into(), start.into(), fuel.into()]);
    f.switch_to_block(outer);
    // Span::new checked both endpoints. The offset can
    // advance by at most MAX_CELLS, including the last increment.
    let item = f.ins().iadd(first, pos);
    emit::Phase::Element {
        header: outer,
        item,
    }
    .emit(&mut f, fail, kernel, &mut values)?;
    let mut args = SmallVec::<[Val; MAX_ARGS]>::new();
    for &out in &kernel.outputs {
        let kind = kernel.nodes[out as usize].kind;
        args.push(Val(Tag::Scalar(kind), values.result(&mut f, kernel, out)?));
    }
    let mut cursor = Cursor {
        remaining,
        top: None,
    };
    let inner = calls::Callee {
        p,
        constants,
        bank,
        fail,
        limit: fail,
        budget: 96,
    };
    let (Val(INT, value), _, edges) = inner.inline(&mut f, id, &args, &mut cursor)? else {
        return None;
    };
    if edges == 0 {
        return None;
    }
    let total = emit::integer(&mut f, fail, op, seed, value)?;
    let next = f.ins().iadd_imm_s(pos, 1);
    let stop = f.ins().icmp(IntCC::Equal, next, len);
    f.ins().brif(
        stop,
        done,
        &[],
        outer,
        &[next.into(), total.into(), cursor.remaining.into()],
    );
    f.switch_to_block(done);
    f.ins().store(MemFlagsData::new(), total, bank, 0);
    let ok = f.ins().iconst(I64, 1);
    f.ins().return_(&[ok]);
    f.switch_to_block(fail);
    let miss = f.ins().iconst(I64, 0);
    f.ins().return_(&[miss]);
    f.seal_all_blocks();
    f.finalize(target);
    module.define_function(function, &mut ctx).ok()?;
    module.finalize_definitions().ok()?;
    Some(function)
}
