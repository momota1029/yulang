//! Each site ends in a native branch. The only back edges enter the
//! traversal with new arguments or resume a statically known parent.
use super::*;
use cranelift_codegen::ir::{AbiParam, SigRef, Signature};
use cranelift_frontend::Variable;

mod control;
mod projections;
mod step;

pub(super) fn compile(
    f: &mut FunctionBuilder,
    t: &Template,
    fixed: usize,
    arms: &mut [Vec<Alternative>],
) -> Option<&'static str> {
    if !(ARGS..=128).contains(&t.width) || t.code.is_empty() || t.code.len() > 256 {
        return None;
    }
    let sig = &mut f.func.signature;
    sig.params.extend([AbiParam::new(I64); 8]);
    sig.returns.push(AbiParam::new(I64));
    let mut projection = Signature::new(f.func.signature.call_conv);
    projection.params.extend([AbiParam::new(I64); 3]);
    projection.returns.push(AbiParam::new(I64));
    let project = f.import_signature(projection);
    let entry = f.create_block();
    let fail = f.create_block();
    let pop = f.create_block();
    f.append_block_param(pop, I64);
    f.append_block_param(pop, I64);
    f.append_block_params_for_function_params(entry);
    f.switch_to_block(entry);
    let &[view, stack, limit, env, links, out, cursor, stop] = f.block_params(entry) else {
        return None;
    };
    let depth = load(f, out, 0);
    let zero = f.ins().iconst(I64, 0);
    let mut g = Graph {
        width: t.width,
        fixed,
        aliases: t.references.len(),
        view,
        stack,
        limit,
        env,
        links,
        out,
        project,
        cursor: variable(f, cursor),
        stop,
        reads: variable(f, zero),
        retry: f.create_block(),
        fail,
        pop,
        frame: variable(f, stack),
        depth: variable(f, depth.tag),
        state: variable(f, depth.bits),
        sends: variable(f, zero),
        count: variable(f, zero),
        sites: (0..t.code.len()).map(|_| f.create_block()).collect(),
        live: vec![false; t.code.len()],
        resumes: Vec::new(),
        returns: false,
    };
    f.ins().jump(g.branch(0)?, &[]);
    for (pc, &op) in t.code.iter().enumerate() {
        if g.live[pc] {
            f.switch_to_block(g.sites[pc]);
            if let Step::Case(x, ..) = op {
                arms[pc] = cases::alternatives(t, x, pc);
            }
            g.step(f, pc, op, &arms[pc])?;
        }
    }
    if g.returns {
        g.pop(f)?;
    }
    f.switch_to_block(g.retry);
    let retry = f.ins().iconst(I64, 4);
    f.ins().return_(&[retry]);
    f.switch_to_block(fail);
    f.ins().return_(&[zero]);
    Some("yu_walk")
}

struct Graph {
    width: usize,
    fixed: usize,
    aliases: usize,
    view: Reg,
    stack: Reg,
    limit: Reg,
    env: Reg,
    links: Reg,
    out: Reg,
    project: SigRef,
    cursor: Variable,
    stop: Reg,
    retry: Block,
    reads: Variable,
    fail: Block,
    pop: Block,
    frame: Variable,
    depth: Variable,
    state: Variable,
    sends: Variable,
    count: Variable,
    sites: Vec<Block>,
    live: Vec<bool>,
    resumes: Vec<(usize, u16)>,
    returns: bool,
}

fn variable(f: &mut FunctionBuilder, init: Reg) -> Variable {
    let v = f.declare_var(I64);
    f.def_var(v, init);
    v
}

fn offset(i: usize) -> i32 {
    // Slots are either local (width <= 128), or named by a u16.
    (i * size_of::<Slot>()) as i32
}

fn load(f: &mut FunctionBuilder, base: Reg, i: usize) -> Pair {
    let at = offset(i);
    Pair {
        tag: f.ins().load(I64, MemFlagsData::new(), base, at),
        bits: f.ins().load(I64, MemFlagsData::new(), base, at + 8),
    }
}

fn store(f: &mut FunctionBuilder, base: Reg, i: usize, x: Pair) {
    let at = offset(i);
    f.ins().store(MemFlagsData::new(), x.tag, base, at);
    f.ins().store(MemFlagsData::new(), x.bits, base, at + 8);
}

impl Graph {
    fn branch(&mut self, pc: usize) -> Option<Block> {
        *self.live.get_mut(pc)? = true;
        Some(self.sites[pc])
    }

    fn read(&self, f: &mut FunctionBuilder, Name(i): Name) -> Option<Pair> {
        if i >= FIXED {
            let n = (i - FIXED) as usize;
            return (n < self.fixed).then(|| load(f, self.env, n));
        }
        let frame = f.use_var(self.frame);
        ((i as usize) < self.width).then(|| load(f, frame, i as usize))
    }

    fn write(&self, f: &mut FunctionBuilder, dst: u16, x: Pair) -> Option<()> {
        let n = dst as usize;
        if n >= self.width {
            return None;
        }
        let frame = f.use_var(self.frame);
        store(f, frame, n, x);
        Some(())
    }

    fn cell(&self, f: &mut FunctionBuilder, i: usize) -> Option<Reg> {
        if i >= self.aliases {
            return None;
        }
        let at = i32::try_from(i.checked_mul(8)?).ok()?;
        Some(f.ins().load(I64, MemFlagsData::new(), self.links, at))
    }

    fn require(&self, f: &mut FunctionBuilder, x: Pair, tag: i64) {
        let bad = f.ins().icmp_imm_s(IntCC::NotEqual, x.tag, tag);
        emit::reject(f, self.fail, bad);
    }
}
