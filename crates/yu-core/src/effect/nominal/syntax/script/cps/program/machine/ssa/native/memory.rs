//! Bind the current invocation's visible slices after selecting the code.
//! Layout is the only column metadata retained by the native cache.
use super::super::{Column, Kind, columns::View};
use super::{Block, FunctionBuilder, I64, InstBuilder, IntCC, MemFlagsData, Reg, emit};
use smallvec::SmallVec;

pub(super) type Layouts = SmallVec<[Layout; 2]>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Layout {
    Words(Kind),
    Range,
}

#[repr(C)]
pub(super) struct Buffer {
    data: *const i64,
    len: usize,
    first: i64,
}

impl Layout {
    pub(super) fn of(column: &Column) -> Option<Self> {
        Some(match column.view()? {
            View::Words(_) | View::Pairs(_) => Self::Words(column.kind()),
            View::Range(..) => Self::Range,
            View::Flat(..) => return None,
        })
    }

    fn kind(self) -> Kind {
        match self {
            Self::Words(kind) => kind,
            Self::Range => Kind::Int,
        }
    }
}

pub(super) fn bind(layouts: &[Layout], columns: &[Column]) -> Option<SmallVec<[Buffer; 2]>> {
    if columns.len() != layouts.len() {
        return None;
    }
    let mut table = SmallVec::new();
    for (&layout, column) in layouts.iter().zip(columns) {
        let view = match column.view()? {
            View::Pairs(w) => View::Words(w.contiguous()?.as_flattened()),
            other => other,
        };
        table.push(match (layout, view) {
            (Layout::Words(kind), View::Words(xs)) if kind == column.kind() => Buffer {
                data: xs.as_ptr(),
                len: xs.len(),
                first: 0,
            },
            (Layout::Range, View::Range(first, len)) => Buffer {
                data: std::ptr::null(),
                len,
                first,
            },
            _ => return None,
        });
    }
    Some(table)
}

pub(super) struct Input {
    layout: Layout,
    base: Reg,
    len: Reg,
}

pub(super) fn inputs(
    f: &mut FunctionBuilder,
    table: Reg,
    layouts: &[Layout],
) -> Option<SmallVec<[Input; 2]>> {
    let mut registers = SmallVec::new();
    for (i, &layout) in layouts.iter().enumerate() {
        let start = i.checked_mul(size_of::<Buffer>())?;
        let mut load = |field| {
            let offset = i32::try_from(start.checked_add(field)?).ok()?;
            Some(f.ins().load(I64, MemFlagsData::new(), table, offset))
        };
        let base = load(match layout {
            Layout::Words(_) => std::mem::offset_of!(Buffer, data),
            Layout::Range => std::mem::offset_of!(Buffer, first),
        })?;
        let len = load(std::mem::offset_of!(Buffer, len))?;
        registers.push(Input { layout, base, len });
    }
    Some(registers)
}

impl Input {
    pub(super) fn read(
        &self,
        f: &mut FunctionBuilder,
        fail: Block,
        index: Reg,
        kind: Kind,
    ) -> Option<Reg> {
        if self.layout.kind() != kind {
            return None;
        }
        // Slice lengths and the validated range length are at most
        // 2^63. This also rejects all negative signed indices.
        let bad = f
            .ins()
            .icmp(IntCC::UnsignedGreaterThanOrEqual, index, self.len);
        emit::reject(f, fail, bad);
        Some(match self.layout {
            Layout::Range => f.ins().iadd(self.base, index),
            Layout::Words(_) => {
                let bytes = f.ins().ishl_imm_u(index, 3);
                let ptr = f.ins().iadd(self.base, bytes);
                f.ins().load(I64, MemFlagsData::new(), ptr, 0)
            }
        })
    }
}
