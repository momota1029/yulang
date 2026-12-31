//! A projection reads either one scratch row from the decoder, or a
//! checked, read-only cursor. Both paths bind exactly the selected arm.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Row {
    base: Reg,
    cached: Reg,
    pub(super) status: Reg,
}

impl Graph {
    pub(super) fn project(&self, f: &mut FunctionBuilder, pc: usize, id: Reg) -> Option<Row> {
        let site = u8::try_from(pc).ok()?;
        let decode = f.create_block();
        let replay = f.create_block();
        let join = f.create_block();
        let base = f.append_block_param(join, I64);
        let pos = f.use_var(self.cursor);
        let cached = f.ins().icmp_imm_s(IntCC::NotEqual, pos, 0);
        f.ins().brif(cached, replay, &[], decode, &[]);

        f.switch_to_block(decode);
        let addr = f
            .ins()
            .iconst(I64, reader::project as *const () as usize as i64);
        let site = f.ins().iconst(I64, i64::from(site));
        let call = f
            .ins()
            .call_indirect(self.project, addr, &[self.view, site, id]);
        let scratch = f.inst_results(call)[0];
        let bad = f.ins().icmp_imm_s(IntCC::Equal, scratch, 0);
        emit::reject(f, self.fail, bad);
        f.ins().jump(join, &[scratch.into()]);

        f.switch_to_block(replay);
        let exhausted = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, pos, self.stop);
        emit::reject(f, self.retry, exhausted);
        // Every data handle was issued by the decoder or input packing.
        // 18 bits of handle and 8 bits of instruction index fit in a word.
        let prefix = f.ins().ishl_imm_u(id, 8);
        let want = f.ins().iadd_imm_s(prefix, pc as i64);
        let key = f.ins().load(I64, MemFlagsData::new(), pos, 8);
        let changed = f.ins().icmp(IntCC::NotEqual, key, want);
        emit::reject(f, self.retry, changed);
        f.ins().jump(join, &[pos.into()]);

        f.switch_to_block(join);
        let status = f.ins().load(I64, MemFlagsData::new(), base, 0);
        let prev = f.use_var(self.reads);
        let count = f.ins().iadd_imm_s(prev, 1);
        f.def_var(self.reads, count);
        Some(Row {
            base,
            cached,
            status,
        })
    }

    pub(super) fn restore(
        &self,
        f: &mut FunctionBuilder,
        row: Row,
        payload: Option<u16>,
        fields: Option<(u16, u16)>,
    ) -> Option<()> {
        let (start, n) = fields.unwrap_or_default();
        let end = start.checked_add(n)?;
        let len = 1 + usize::from(payload.is_some()) + usize::from(n);
        if len > reader::ROW {
            return None;
        }
        let tail = f.ins().iadd_imm_s(row.base, i64::from(offset(len)));
        let zero = f.ins().iconst(I64, 0);
        let next = f.ins().select(row.cached, tail, zero);
        // The decoder owns a full scratch row. For replay verify that
        // even the last field fits before reading any payload slot.
        if len > 1 {
            let left = f.ins().isub(self.stop, row.base);
            let short = f
                .ins()
                .icmp_imm_s(IntCC::UnsignedLessThan, left, i64::from(offset(len)));
            let truncated = f.ins().band(row.cached, short);
            emit::reject(f, self.retry, truncated);
        }
        f.def_var(self.cursor, next);
        for (i, dst) in payload.into_iter().chain(start..end).enumerate() {
            let x = load(f, row.base, i + 1);
            self.write(f, dst, x)?;
        }
        Some(())
    }
}
