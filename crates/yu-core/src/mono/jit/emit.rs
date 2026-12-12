//! One control-flow graph per group. Entry and chain returns use a
//! dense jump table. A tail call is a direct edge with two SSA arguments.
use super::{CHAIN, RETRY, RETURN, Record, TIMEOUT};
use crate::mono::{Arm, Block as Body, Jump, Operand};
use cranelift_codegen::ir::{
    AbiParam, Block, InstBuilder, JumpTableData, MemFlagsData, UserFuncName, Value,
    condcodes::IntCC,
    types::{I32, I64},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITModule;
use cranelift_module::{Linkage, Module};
use std::mem::offset_of;

pub(super) fn compile(module: &mut JITModule, code: &[Body]) -> Result<*const u8, super::Error> {
    let target = module.target_config();
    let mut ctx = module.make_context();
    let sig = &mut ctx.func.signature;
    sig.params
        .extend([I32, I64, I64, target.pointer_type()].map(AbiParam::new));
    sig.returns.push(AbiParam::new(I32));
    let id = module.declare_function("yu_group", Linkage::Local, sig)?;
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    let mut state = FunctionBuilderContext::new();
    let mut f = FunctionBuilder::new(&mut ctx.func, &mut state);
    let start = f.create_block();
    f.append_block_params_for_function_params(start);
    f.switch_to_block(start);
    let &[pc, depth, word, out] = f.block_params(start) else {
        unreachable!()
    };
    let retry = f.create_block();
    let timeout = f.create_block();
    let bodies: Vec<_> = code
        .iter()
        .map(|_| {
            let b = f.create_block();
            f.append_block_param(b, I64);
            f.append_block_param(b, I64);
            b
        })
        .collect();
    let cx = Group { out, retry, bodies };
    let entries: Vec<_> = code.iter().map(|_| f.create_block()).collect();
    let default = f.func.dfg.block_call(retry, &[]);
    let calls = entries
        .iter()
        .map(|&b| f.func.dfg.block_call(b, &[]))
        .collect::<Vec<_>>();
    let table = f.create_jump_table(JumpTableData::new(default, &calls));
    f.ins().br_table(pc, table);
    for (i, b) in entries.into_iter().enumerate() {
        f.switch_to_block(b);
        f.ins().jump(cx.bodies[i], &[depth.into(), word.into()]);
    }
    for (i, body) in code.iter().enumerate() {
        let label = cx.bodies[i];
        f.switch_to_block(label);
        let &[d, x] = f.block_params(label) else {
            unreachable!()
        };
        let enter = f.create_block();
        f.ins().brif(d, enter, &[], timeout, &[]);
        f.switch_to_block(enter);
        let next = f.ins().iadd_imm_s(d, -1);
        match body {
            Body::One(a) => cx.arm(&mut f, a, next, x),
            Body::IfZero(yes, no) => {
                let yes_block = f.create_block();
                let no_block = f.create_block();
                f.ins().brif(x, no_block, &[], yes_block, &[]);
                f.switch_to_block(yes_block);
                cx.arm(&mut f, yes, next, x);
                f.switch_to_block(no_block);
                cx.arm(&mut f, no, next, x);
            }
        }
    }
    for (b, flag) in [(retry, RETRY), (timeout, TIMEOUT)] {
        f.switch_to_block(b);
        finish(&mut f, flag);
    }
    f.seal_all_blocks();
    f.finalize(target);
    module.define_function(id, &mut ctx)?;
    module.finalize_definitions()?;
    Ok(module.get_finalized_function(id))
}

struct Group {
    out: Value,
    retry: Block,
    bodies: Vec<Block>,
}

impl Group {
    fn arm(&self, f: &mut FunctionBuilder<'_>, arm: &Arm, d: Value, x: Value) {
        let word = match &arm.operand {
            Operand::Input => x,
            Operand::Const(n) => match i64::try_from(n) {
                Ok(v) => f.ins().iconst(I64, v),
                Err(_) => {
                    f.ins().jump(self.retry, &[]);
                    return;
                }
            },
            Operand::Pred => {
                let ok = f.create_block();
                let min = f.ins().icmp_imm_s(IntCC::Equal, x, i64::MIN);
                f.ins().brif(min, self.retry, &[], ok, &[]);
                f.switch_to_block(ok);
                f.ins().iadd_imm_s(x, -1)
            }
        };
        let store = |f: &mut FunctionBuilder<'_>, v, offset: usize| {
            f.ins()
                .store(MemFlagsData::new(), v, self.out, offset as i32);
        };
        match arm.jump {
            Jump::Call(i) => {
                f.ins().jump(self.bodies[i], &[d.into(), word.into()]);
            }
            Jump::Ret => {
                store(f, word, offset_of!(Record, word));
                finish(f, RETURN);
            }
            Jump::Chain(i, j) => {
                let first = f.ins().iconst(I32, i as i64);
                let second = f.ins().iconst(I32, j as i64);
                store(f, word, offset_of!(Record, word));
                store(f, d, offset_of!(Record, depth));
                store(f, first, offset_of!(Record, first));
                store(f, second, offset_of!(Record, second));
                finish(f, CHAIN);
            }
        }
    }
}

fn finish(f: &mut FunctionBuilder<'_>, flag: u32) {
    let tag = f.ins().iconst(I32, i64::from(flag));
    f.ins().return_(&[tag]);
}
