//! A data word is an index into a checked, invocation-local borrow table.
//! Machine code never reads a Rust enum or dereferences a guest value.
use super::*;

#[derive(Clone, Copy)]
#[repr(C)]
pub(super) struct Slot {
    pub(super) tag: i64,
    pub(super) bits: i64,
}

impl Slot {
    const EMPTY: Self = Self { tag: UNIT, bits: 0 };

    pub(super) fn scalar(x: Word) -> Option<Self> {
        let (tag, bits) = match x {
            Word::Unit => return Some(Self::EMPTY),
            Word::Int(x) => (INT, x),
            Word::Float(x) => (FLOAT, x as i64),
            Word::Bit(x) => (BIT, i64::from(x)),
            _ => return None,
        };
        Some(Self { tag, bits })
    }

    fn word(self) -> Option<Word> {
        Some(match self.tag {
            UNIT => Word::Unit,
            INT => Word::Int(self.bits),
            FLOAT => Word::Float(self.bits as u64),
            BIT if matches!(self.bits, 0 | 1) => Word::Bit(self.bits != 0),
            _ => return None,
        })
    }
}

use super::reader::View;

impl Kernel {
    pub(super) fn run(
        &self,
        t: &Template,
        p: &Program,
        remaining: usize,
        inputs: &Inputs<'_>,
        tree: usize,
        mut trace: Option<&mut Trace>,
        report: &mut WalkNative,
    ) -> Option<Completed> {
        if !std::ptr::eq(self.owner.as_ptr(), t) {
            return None;
        }
        // A replay can discover an unseen branch. One fresh attempt is
        // enough: in recording mode there is no borrowed row cursor.
        for _ in 0..2 {
            let mut view = View {
                record: None,
                row: [Slot::EMPTY; reader::ROW],
                calls: 0,
                p,
                t,
                data: SmallVec::new(),
                arms: &self.arms,
            };
            let mut fixed = SmallVec::<[Slot; 16]>::new();
            for &x in &inputs.fixed {
                fixed.push(view.pack(x)?);
            }
            if fixed.len() != self.fixed || inputs.aliases.len() != t.references.len() {
                return None;
            }
            let mut cells = SmallVec::<[Slot; 4]>::new();
            for &(_, value) in &inputs.cells {
                cells.push(Slot::scalar(value)?);
            }
            // Each alias names a slot, not a copy of its initial value.
            // The array cannot grow while its pointers are in use.
            let start = cells.as_mut_ptr();
            let mut links = SmallVec::<[*mut Slot; 4]>::new();
            for &i in &inputs.aliases {
                if i >= cells.len() {
                    return None;
                }
                links.push(start.wrapping_add(i));
            }

            let mut stack = vec![Slot::EMPTY; self.frames * (t.width + 1)];
            for (slot, &x) in stack.iter_mut().zip(&inputs.initial) {
                *slot = view.pack(x)?;
            }
            let mut cursor = std::ptr::null();
            let mut stop = std::ptr::null();
            if let Some(log) = trace.as_deref_mut() {
                let root = stack[tree];
                if root.tag != DATA {
                    return None;
                }
                log.prepare(root.bits as usize, view.data.len());
                if log.rows.is_empty() {
                    view.record = Some(log);
                } else {
                    let range = log.rows.as_ptr_range();
                    cursor = range.start;
                    stop = range.end;
                }
            }
            let mut result = [remaining as i64, inputs.state, 0, 0, 0, 0];
            type Entry = unsafe extern "C" fn(
                *mut View<'_, '_, '_>,
                *mut Slot,
                *const Slot,
                *const Slot,
                *const *mut Slot,
                *mut i64,
                *const Slot,
                *const Slot,
            ) -> i64;
            // SAFETY: code::compile generates this exact native ABI on 64-bit
            // hosts. This module is pinned and tied to t by weak identity.
            // Only whole frames are pushed, with a strict end test. All slot
            // indices are checked against the same width, fixed and link lengths.
            // Only result[0..6] and slots in stack and cells are written by
            // the kernel. A non-null cursor is a checked subrange of the
            // immutable log. In this mode no decoder call can mutate it.
            // Otherwise the decoder supplies a live row of reader::ROW slots.
            // The view and all buffers stay alive throughout this single call.
            let call = unsafe { std::mem::transmute::<*const u8, Entry>(self.function.pointer()?) };
            let end = stack.as_ptr_range().end;
            let status = unsafe {
                call(
                    &mut view,
                    stack.as_mut_ptr(),
                    end,
                    fixed.as_ptr(),
                    links.as_ptr(),
                    result.as_mut_ptr(),
                    cursor,
                    stop,
                )
            };
            report.decoded += view.calls;
            if status == 4 {
                report.restarts += 1;
                trace.as_deref_mut()?.rows.clear();
                continue;
            }
            if status == 0 {
                return None;
            }
            let [tag, bits, state, requests, steps, reads] = result;
            let word = Slot { tag, bits }.word()?;
            let exit = match (status, word) {
                (1, x) => Exit::Return(x.expand()),
                (2, x) => Exit::Stop(x.expand()),
                (3, Word::Int(x)) => Exit::Abort(V::Small(x)),
                _ => return None,
            };
            let mut updates = Cells::new();
            for (&(at, _), slot) in inputs.cells.iter().zip(cells) {
                updates.push((at, slot.word()?));
            }
            if !cursor.is_null() {
                report.replayed += reads as usize;
            }
            return Some(Completed {
                steps: steps as usize,
                exit,
                cells: updates,
                requests: requests as usize,
                state,
            });
        }
        None
    }
}
