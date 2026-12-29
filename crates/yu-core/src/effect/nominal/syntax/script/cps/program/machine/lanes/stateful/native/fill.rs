//! A finite, constant-stride assignment is the last effect in a
//! successful outer item. No exit to the interpreter after the first store.
use super::*;

impl Body<'_> {
    pub(super) fn fill(&self, f: &mut FunctionBuilder, slots: &Registers, op: Fill) -> Option<Reg> {
        let reg = |slot: Slot| slots[slot as usize];
        let (first, end, old) = (reg(op.first)?, reg(op.end)?, reg(op.count)?);
        let check = f.create_block();
        let stores = f.create_block();
        let join = f.create_block();
        let published = f.append_block_param(join, I64);
        let cc = if op.inclusive {
            IntCC::SignedGreaterThan
        } else {
            IntCC::SignedGreaterThanOrEqual
        };
        let empty = f.ins().icmp(cc, first, end);
        f.ins().brif(empty, join, &[old.into()], check, &[]);

        f.switch_to_block(check);
        // first <= last in signed order, so the unsigned difference
        // is exact even across zero. Cap before adding one.
        let last = f.ins().iadd_imm_s(end, -i64::from(!op.inclusive));
        let distance = f.ins().isub(last, first);
        let limit = f.ins().iconst(I64, MAX_CELLS as i64);
        let room = f.ins().isub(limit, old);
        let large = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, distance, room);
        emit::reject(f, self.done, large);
        let n = f.ins().iadd_imm_s(distance, 1);
        let total = f.ins().iadd(old, n);
        let stride = reg(op.stride)?;
        let start = emit::integer(f, self.done, Arithmetic::Mul, first, stride)?;
        let finish = emit::integer(f, self.done, Arithmetic::Mul, last, stride)?;
        let col = self.checked(f, op.column, start)?;
        if col.mode != Access::Write {
            return None;
        }
        self.checked(f, op.column, finish)?;
        let index = f.append_block_param(stores, I64);
        let left = f.append_block_param(stores, I64);
        f.ins().jump(stores, &[start.into(), n.into()]);
        f.switch_to_block(stores);
        // StridedWrites.endpoints and commit: each address is inside
        // this same writable slice. A final unused addition may wrap.
        let at = address(f, col.data, index);
        f.ins().store(MemFlagsData::new(), reg(op.value)?, at, 0);
        let next = f.ins().iadd(index, stride);
        let left = f.ins().iadd_imm_s(left, -1);
        f.ins().brif(
            left,
            stores,
            &[next.into(), left.into()],
            join,
            &[total.into()],
        );
        f.switch_to_block(join);
        Some(published)
    }
}
