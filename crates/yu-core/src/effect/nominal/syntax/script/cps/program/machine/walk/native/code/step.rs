//! Follow only the selected path. Each resume binds the reply and
//! advances the private handler state before control continues.
use super::*;

impl Graph {
    fn charge(&self, f: &mut FunctionBuilder, n: usize) {
        if n == 0 {
            return;
        }
        let count = f.use_var(self.count);
        let used = f.ins().iadd_imm_s(count, n as i64);
        f.def_var(self.count, used);
        let over = f
            .ins()
            .icmp_imm_s(IntCC::UnsignedGreaterThan, used, run::MAX_STEPS as i64);
        emit::reject(f, self.fail, over);
    }

    pub(super) fn step(
        &mut self,
        f: &mut FunctionBuilder,
        pc: usize,
        op: Step,
        arms: &[Alternative],
    ) -> Option<()> {
        self.charge(f, 1);
        match op {
            Step::Case(x, ..) | Step::Item(x, ..) | Step::Unpack(x, ..) | Step::Length(x, _) => {
                let data = self.read(f, x)?;
                self.require(f, data, DATA);
                let row = self.project(f, pc, data.bits)?;
                let status = row.status;
                if let Step::Case(..) = op {
                    // Count only the tested alternatives and any unpack
                    // actually performed on the selected branch.
                    for (i, arm) in arms.iter().enumerate() {
                        let matched = f.ins().icmp_imm_s(IntCC::Equal, status, i as i64 + 1);
                        let hit = f.create_block();
                        let next = f.create_block();
                        f.ins().brif(matched, hit, &[], next, &[]);
                        f.switch_to_block(hit);
                        self.restore(f, row, arm.payload, arm.unpack)?;
                        self.charge(f, i + usize::from(arm.unpack.is_some()));
                        f.ins().jump(self.branch(arm.next)?, &[]);
                        f.switch_to_block(next);
                    }
                    self.restore(f, row, None, None)?;
                    let miss = arms.last()?.miss;
                    self.charge(f, arms.len() - 1);
                    f.ins().jump(self.branch(miss)?, &[]);
                    return Some(());
                }
                match op {
                    Step::Unpack(_, dst, n) => self.restore(f, row, None, Some((dst, n)))?,
                    Step::Item(_, _, dst) | Step::Length(_, dst) => {
                        self.restore(f, row, Some(dst), None)?
                    }
                    _ => return None,
                }
            }
            Step::Unless(x, miss) => {
                let b = self.read(f, x)?;
                self.require(f, b, BIT);
                f.ins()
                    .brif(b.bits, self.branch(pc + 1)?, &[], self.branch(miss)?, &[]);
                return Some(());
            }
            Step::Jump(target) => {
                f.ins().jump(self.branch(target)?, &[]);
                return Some(());
            }
            Step::Load(i, dst) => {
                let ptr = self.cell(f, i)?;
                let x = load(f, ptr, 0);
                self.write(f, dst, x)?;
            }
            Step::Store(i, x) => {
                let ptr = self.cell(f, i)?;
                let v = self.read(f, x)?;
                let old = load(f, ptr, 0);
                let changed = f.ins().icmp(IntCC::NotEqual, old.tag, v.tag);
                emit::reject(f, self.fail, changed);
                store(f, ptr, 0, v);
            }
            Step::ToFloat(x, dst) => {
                let v = self.read(f, x)?;
                let real = arithmetic::real(f, self.fail, v);
                let tag = f.ins().iconst(I64, FLOAT);
                let bits = f.ins().bitcast(I64, MemFlagsData::new(), real);
                self.write(f, dst, Pair { tag, bits })?;
            }
            Step::RequireFloat(x) => {
                let v = self.read(f, x)?;
                self.require(f, v, FLOAT);
            }
            Step::Binary(a, op, b, dst) => {
                let a = self.read(f, a)?;
                let b = self.read(f, b)?;
                let v = arithmetic::binary(f, self.fail, op, a, b)?;
                self.write(f, dst, v)?;
            }
            Step::Divide(a, op, b, dst) => {
                let a = self.read(f, a)?;
                let b = self.read(f, b)?;
                self.require(f, a, INT);
                self.require(f, b, INT);
                let bits = emit::divide(f, self.fail, op, a.bits, b.bits);
                self.write(f, dst, Pair { tag: a.tag, bits })?;
            }
            Step::Not(x, dst) => {
                let x = self.read(f, x)?;
                self.require(f, x, BIT);
                let bits = f.ins().bxor_imm_u(x.bits, 1);
                self.write(f, dst, Pair { tag: x.tag, bits })?;
            }
            Step::Request(payload, dst) => {
                let v = self.read(f, payload)?;
                self.require(f, v, INT);
                let bits = f.use_var(self.state);
                self.write(f, dst, Pair { tag: v.tag, bits })?;
            }
            Step::Resume { reply, next, dst } => {
                let reply = self.read(f, reply)?;
                let next = self.read(f, next)?;
                self.require(f, next, INT);
                let invalid = f.ins().icmp_imm_s(IntCC::Equal, reply.tag, DATA);
                emit::reject(f, self.fail, invalid);
                f.def_var(self.state, next.bits);
                let previous = f.use_var(self.sends);
                let count = f.ins().iadd_imm_s(previous, 1);
                f.def_var(self.sends, count);
                self.write(f, dst, reply)?;
            }
            Step::Stop(x) | Step::Abort(x) => {
                let answer = self.read(f, x)?;
                self.finish(f, answer, if matches!(op, Step::Stop(_)) { 2 } else { 3 });
                return Some(());
            }
            Step::Descend { args, cost, result } => return self.descend(f, pc, args, cost, result),
            Step::Return(x) => {
                let x = self.read(f, x)?;
                self.returns = true;
                f.ins().jump(self.pop, &[x.tag.into(), x.bits.into()]);
                return Some(());
            }
            Step::Reject => {
                f.ins().jump(self.fail, &[]);
                return Some(());
            }
        }
        f.ins().jump(self.branch(pc + 1)?, &[]);
        Some(())
    }
}
