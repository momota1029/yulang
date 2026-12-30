//! NativeFrames.execute: one private slot after the payload contains
//! the parent's return label and remaining language depth.
use super::*;

impl Graph {
    pub(super) fn descend(
        &mut self,
        f: &mut FunctionBuilder,
        pc: usize,
        args: [Name; ARGS],
        cost: usize,
        result: Option<u16>,
    ) -> Option<()> {
        let depth = f.use_var(self.depth);
        let cost = i64::try_from(cost).ok()?;
        if cost != 0 {
            let exhausted = f.ins().icmp_imm_s(IntCC::UnsignedLessThan, depth, cost);
            emit::reject(f, self.fail, exhausted);
            let reduced = f.ins().iadd_imm_s(depth, -cost);
            f.def_var(self.depth, reduced);
        }
        // Read all arguments before overwriting any of them on a tail edge.
        let args = args.map(|x| self.read(f, x));
        let frame = f.use_var(self.frame);
        let dst = if let Some(result) = result {
            self.branch(pc + 1)?;
            self.resumes.push((pc + 1, result));
            let next = f.ins().iadd_imm_s(frame, i64::from(offset(self.width + 1)));
            let full = f
                .ins()
                .icmp(IntCC::UnsignedGreaterThanOrEqual, next, self.limit);
            emit::reject(f, self.fail, full);
            let label = f.ins().iconst(I64, (pc + 1) as i64);
            store(
                f,
                frame,
                self.width,
                Pair {
                    tag: label,
                    bits: depth,
                },
            );
            f.def_var(self.frame, next);
            next
        } else {
            frame
        };
        for (i, x) in args.into_iter().enumerate() {
            store(f, dst, i, x?);
        }
        f.ins().jump(self.sites[0], &[]);
        Some(())
    }

    pub(super) fn pop(&self, f: &mut FunctionBuilder) -> Option<()> {
        f.switch_to_block(self.pop);
        let params = f.block_params(self.pop);
        let x = Pair {
            tag: params[0],
            bits: params[1],
        };
        if !self.resumes.is_empty() {
            let done = f.create_block();
            let resume = f.create_block();
            let frame = f.use_var(self.frame);
            let empty = f.ins().icmp(IntCC::Equal, frame, self.stack);
            f.ins().brif(empty, done, &[], resume, &[]);
            f.switch_to_block(resume);
            let parent = f
                .ins()
                .iadd_imm_s(frame, -i64::from(offset(self.width + 1)));
            let saved = load(f, parent, self.width);
            f.def_var(self.frame, parent);
            f.def_var(self.depth, saved.bits);
            // Return addresses are ordinals, never machine pointers.
            for &(pc, dst) in &self.resumes {
                let hit = f.create_block();
                let next = f.create_block();
                let matches = f.ins().icmp_imm_s(IntCC::Equal, saved.tag, pc as i64);
                f.ins().brif(matches, hit, &[], next, &[]);
                f.switch_to_block(hit);
                self.write(f, dst, x)?;
                f.ins().jump(self.sites[pc], &[]);
                f.switch_to_block(next);
            }
            f.ins().jump(self.fail, &[]);
            f.switch_to_block(done);
        }
        self.finish(f, x, 1);
        Some(())
    }

    pub(super) fn finish(&self, f: &mut FunctionBuilder, x: Pair, status: i64) {
        let state = f.use_var(self.state);
        let requests = f.use_var(self.sends);
        let steps = f.use_var(self.count);
        store(f, self.out, 0, x);
        store(
            f,
            self.out,
            1,
            Pair {
                tag: state,
                bits: requests,
            },
        );
        f.ins().store(MemFlagsData::new(), steps, self.out, 32);
        let reads = f.use_var(self.reads);
        f.ins().store(MemFlagsData::new(), reads, self.out, 40);
        let result = f.ins().iconst(I64, status);
        f.ins().return_(&[result]);
    }
}
