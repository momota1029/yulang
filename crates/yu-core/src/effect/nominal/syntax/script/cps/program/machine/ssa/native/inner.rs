//! One live inner header. A closed scalar step has no nested calls.
//! Only its parameters and its remaining visits cross the back edge.
use super::*;

pub(super) struct Cycle {
    header: Id,
    head: Block,
    left: Reg,
    exit: Option<(Id, Block)>,
}

impl Cycle {
    pub(super) fn begin(
        f: &mut FunctionBuilder,
        plan: &Plan,
        header: Id,
        width: usize,
        values: &mut [Option<Reg>],
    ) -> Option<Self> {
        let head = f.create_block();
        let left = f.append_block_param(head, I64);
        let limit = f.ins().iconst(I64, super::super::INNER_VISITS as i64);
        let mut args = vec![BlockArg::from(limit)];
        for j in header + 1..=header + width {
            let Op::Parameter(source) = plan.nodes.get(j)?.op else {
                return None;
            };
            args.push((*values.get(source)?)?.into());
            values[j] = Some(f.append_block_param(head, I64));
        }
        f.ins().jump(head, &args);
        f.switch_to_block(head);
        Some(Self {
            header,
            head,
            left,
            exit: None,
        })
    }

    pub(super) fn branch(
        &mut self,
        f: &mut FunctionBuilder,
        test: Reg,
        again: bool,
        back: Id,
    ) -> Option<()> {
        if self.exit.is_some() {
            return None;
        }
        let step = f.create_block();
        let done = f.create_block();
        self.exit = Some((back, done));
        let (yes, no) = if again { (step, done) } else { (done, step) };
        f.ins().brif(test, yes, &[], no, &[]);
        f.switch_to_block(step);
        Some(())
    }

    pub(super) fn finish(
        self,
        f: &mut FunctionBuilder,
        header: Id,
        id: Id,
        values: &[Option<Reg>],
        fail: Block,
    ) -> Option<()> {
        let (back, done) = self.exit?;
        if self.header != header || back != id {
            return None;
        }
        let width = f.block_params(self.head).len() - 1;
        let remaining = f.ins().iadd_imm_s(self.left, -1);
        let mut args = vec![BlockArg::from(remaining)];
        for &value in values.get(id.checked_sub(width)?..id)? {
            args.push(value?.into());
        }
        f.ins().brif(remaining, self.head, &args, fail, &[]);
        f.switch_to_block(done);
        Some(())
    }
}
