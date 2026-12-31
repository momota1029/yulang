//! The invocation supplies initialized, disjoint work buffers. Only their
//! logical lengths change. No pointer, length or limit is part of the plan.
use super::super::memory::Buffer;
use super::{Block, FunctionBuilder, I64, InstBuilder, IntCC, MemFlagsData, Reg, emit};
use smallvec::SmallVec;
use std::mem::offset_of;

#[repr(C)]
pub(super) struct Descriptor {
    base: *mut i64,
    len: usize,
    limit: usize,
}

pub(super) fn invoke(
    buffers: &mut [Buffer],
    call: impl FnOnce(*mut Descriptor) -> i64,
) -> Option<i64> {
    if buffers.is_empty() {
        // The checked descriptor count is zero. No access can be emitted.
        return Some(call(std::ptr::null_mut()));
    }
    let mut table = SmallVec::<[Descriptor; 2]>::new();
    for buffer in &mut *buffers {
        buffer.materialize()?;
        let len = buffer.words.len();
        let limit = buffer.limit;
        buffer
            .words
            .try_reserve_exact(limit.checked_sub(len)?)
            .ok()?;
        buffer.words.resize(limit, 0);
        table.push(Descriptor {
            base: buffer.words.as_mut_ptr(),
            len,
            limit,
        });
    }
    // Do not move, resize or access the vectors during this call. The
    // generated code updates only the len fields and the private words.
    let status = call(table.as_mut_ptr());
    if status != 0 {
        for (buffer, descriptor) in buffers.iter_mut().zip(&table) {
            buffer.words.truncate(descriptor.len);
        }
    }
    Some(status)
}

pub(super) struct Array {
    data: Reg,
    limit: Reg,
    table: Reg,
    length: i32,
}

pub(super) fn arrays(
    f: &mut FunctionBuilder,
    table: Reg,
    count: usize,
) -> Option<SmallVec<[Array; 2]>> {
    let mut arrays = SmallVec::new();
    for i in 0..count {
        let start = i.checked_mul(size_of::<Descriptor>())?;
        let field = |offset| i32::try_from(start.checked_add(offset)?).ok();
        let mut load = |at| Some(f.ins().load(I64, MemFlagsData::new(), table, field(at)?));
        arrays.push(Array {
            data: load(offset_of!(Descriptor, base))?,
            limit: load(offset_of!(Descriptor, limit))?,
            table,
            length: field(offset_of!(Descriptor, len))?,
        });
    }
    Some(arrays)
}

impl Array {
    pub(super) fn size(&self, f: &mut FunctionBuilder) -> Reg {
        // A push on the selected edge must be visible even before the
        // back edge. Only the base and allocation limit are invariant.
        f.ins()
            .load(I64, MemFlagsData::new(), self.table, self.length)
    }

    pub(super) fn peek(&self, f: &mut FunctionBuilder, fail: Block, i: Reg) -> Reg {
        let len = self.size(f);
        let addr = self.address(f, fail, i, len);
        f.ins().load(I64, MemFlagsData::new(), addr, 0)
    }

    pub(super) fn write(&self, f: &mut FunctionBuilder, fail: Block, i: Reg, x: Reg) {
        let len = self.size(f);
        let addr = self.address(f, fail, i, len);
        f.ins().store(MemFlagsData::new(), x, addr, 0);
    }

    pub(super) fn push(&self, f: &mut FunctionBuilder, fail: Block, x: Reg) {
        let len = self.size(f);
        let addr = self.address(f, fail, len, self.limit);
        f.ins().store(MemFlagsData::new(), x, addr, 0);
        let next = f.ins().iadd_imm_s(len, 1);
        f.ins()
            .store(MemFlagsData::new(), next, self.table, self.length);
    }

    fn address(&self, f: &mut FunctionBuilder, fail: Block, index: Reg, bound: Reg) -> Reg {
        // Both limits are at most a live Vec<i64>'s length, so the unsigned
        // comparison rejects negative indices and the byte offset fits.
        let bad = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, index, bound);
        emit::reject(f, fail, bad);
        let bytes = f.ins().ishl_imm_u(index, 3);
        f.ins().iadd(self.data, bytes)
    }
}
