//! Explicit continuations for integer self calls. The generated code
//! branches back to a single header. No recursion on the machine stack.
use super::*;

pub(super) struct Stack {
    first: Reg,
    limit: Reg,
    pop: Block,
    labels: Vec<Block>,
}

const BYTES: i64 = (FRAME * 8) as i64;

impl Stack {
    pub(super) fn new(
        f: &mut FunctionBuilder,
        bank: Reg,
        head: Block,
        initial: &mut Vec<BlockArg>,
    ) -> (Self, Reg) {
        let first = f.ins().iadd_imm_s(bank, (8 * HEADER) as i64);
        let depth = f
            .ins()
            .load(I64, MemFlagsData::new(), bank, (8 * MAX_ARGS) as i32);
        let width = f.ins().iconst(I64, BYTES);
        let size = f.ins().imul(depth, width);
        let limit = f.ins().iadd(first, size);
        let top = f.append_block_param(head, I64);
        initial.push(first.into());
        let pop = f.create_block();
        for _ in 0..3 {
            f.append_block_param(pop, I64);
        }
        (
            Self {
                first,
                limit,
                pop,
                labels: Vec::new(),
            },
            top,
        )
    }

    pub(super) fn push(
        &mut self,
        f: &mut FunctionBuilder,
        fail: Block,
        top: Reg,
        prefix: &[Val],
    ) -> Option<(Reg, Block)> {
        if prefix.len() >= FRAME || self.labels.len() == 8 {
            return None;
        }
        // IntegerStack.depth and spill. Each address belongs to the
        // slot just checked, including the final eight-byte value.
        let full = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, top, self.limit);
        emit::reject(f, fail, full);
        let label = f.ins().iconst(I64, self.labels.len() as i64);
        f.ins().store(MemFlagsData::new(), label, top, 0);
        for (i, &Val(_, x)) in prefix.iter().enumerate() {
            f.ins()
                .store(MemFlagsData::new(), x, top, (8 * (i + 1)) as i32);
        }
        let resume = f.create_block();
        for _ in 0..3 {
            f.append_block_param(resume, I64);
        }
        self.labels.push(resume);
        Some((f.ins().iadd_imm_s(top, BYTES), resume))
    }

    pub(super) fn restore(
        f: &mut FunctionBuilder,
        resume: Block,
        prefix: &mut [Val],
    ) -> (Val, Cursor) {
        f.switch_to_block(resume);
        let [answer, remaining, top] = parameters(f, resume);
        for (i, Val(kind, x)) in prefix.iter_mut().enumerate() {
            *x = f
                .ins()
                .load(kind.ty(), MemFlagsData::new(), top, (8 * (i + 1)) as i32);
        }
        (
            Val(Kind::Int, answer),
            Cursor {
                remaining,
                top: Some(top),
            },
        )
    }

    pub(super) fn leave(&self, f: &mut FunctionBuilder, value: Val, cursor: Cursor) -> Option<()> {
        let Val(Kind::Int, x) = value else {
            return None;
        };
        f.ins().jump(
            self.pop,
            &[x.into(), cursor.remaining.into(), cursor.top?.into()],
        );
        Some(())
    }

    pub(super) fn finish(self, f: &mut FunctionBuilder, bank: Reg) -> Option<()> {
        let (&last, rest) = self.labels.split_last()?;
        f.switch_to_block(self.pop);
        let [result, remaining, top] = parameters(f, self.pop);
        let answer = f.create_block();
        let call = f.create_block();
        let empty = f.ins().icmp(IntCC::Equal, top, self.first);
        f.ins().brif(empty, answer, &[], call, &[]);
        f.switch_to_block(answer);
        f.ins().store(MemFlagsData::new(), result, bank, 0);
        let tag = f.ins().iconst(I64, 1);
        f.ins().return_(&[tag]);
        f.switch_to_block(call);
        // Every nonempty frame was initialized by one push. The caller
        // has its own prefix and its own return label in that frame.
        let parent = f.ins().iadd_imm_s(top, -BYTES);
        let label = f.ins().load(I64, MemFlagsData::new(), parent, 0);
        let values = [result.into(), remaining.into(), parent.into()];
        for (i, &resume) in rest.iter().enumerate() {
            let matches = f.ins().icmp_imm_s(IntCC::Equal, label, i as i64);
            let next = f.create_block();
            f.ins().brif(matches, resume, &values, next, &[]);
            f.switch_to_block(next);
        }
        f.ins().jump(last, &values);
        Some(())
    }
}

fn parameters(f: &FunctionBuilder, block: Block) -> [Reg; 3] {
    f.block_params(block)
        .try_into()
        .expect("result, fuel and stack pointer")
}
