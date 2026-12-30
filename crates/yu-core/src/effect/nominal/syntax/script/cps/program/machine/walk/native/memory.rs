//! A data word is an index into a checked, invocation-local borrow table.
//! Machine code never reads a Rust enum or dereferences a guest value.
use super::*;

#[derive(Clone, Copy)]
#[repr(C)]
pub(super) struct Slot {
    tag: i64,
    bits: i64,
}

impl Slot {
    const EMPTY: Self = Self { tag: UNIT, bits: 0 };

    fn scalar(x: Word) -> Option<Self> {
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

pub(super) struct View<'p, 'a> {
    p: &'p Program,
    t: &'p Template,
    arms: &'p [Vec<Alternative>],
    data: SmallVec<[&'a V; 64]>,
}

impl<'a> View<'_, 'a> {
    fn pack(&mut self, x: Cell<'a>) -> Option<Slot> {
        match x {
            Cell::Data(v) if self.data.len() < run::MAX_VALUES => {
                let bits = self.data.len() as i64;
                self.data.push(v);
                Some(Slot { tag: DATA, bits })
            }
            Cell::Scalar(w) => Slot::scalar(w),
            _ => None,
        }
    }

    fn unpack(&mut self, frame: &mut [Slot], value: &'a V, dst: u16, n: u16) -> Option<()> {
        let V::Tuple(fields, false) = value else {
            return None;
        };
        if fields.len() != n as usize {
            return None;
        }
        let out = frame.get_mut(dst as usize..dst as usize + fields.len())?;
        for (slot, field) in out.iter_mut().zip(fields.iter()) {
            *slot = self.pack(Cell::input(field)?)?;
        }
        Some(())
    }

    fn project(&mut self, frame: &mut [Slot], pc: usize, id: usize) -> Option<i64> {
        let value = *self.data.get(id)?;
        let (dst, field) = match (*self.t.code.get(pc)?, value) {
            (Step::Case(..), V::Variant(v, false)) => {
                for (i, arm) in self.arms.get(pc)?.iter().enumerate() {
                    if v.0.name != self.p.cases.get(arm.key as usize)?.name {
                        continue;
                    }
                    if let Some(dst) = arm.payload {
                        let payload = v.1.as_ref()?;
                        *frame.get_mut(dst as usize)? = self.pack(Cell::input(payload)?)?;
                        if let Some((start, n)) = arm.unpack {
                            self.unpack(frame, payload, start, n)?;
                        }
                    }
                    return Some(i as i64 + 1);
                }
                return Some(-1);
            }
            (Step::Unpack(_, dst, n), v) => {
                self.unpack(frame, v, dst, n)?;
                return Some(1);
            }
            (Step::Item(_, i, dst), V::Tuple(fields, false)) => (dst, fields.get(i)?),
            (Step::Length(_, dst), v) => {
                let n = primitive::length(v.text().ok()?);
                *frame.get_mut(dst as usize)? = Slot {
                    tag: INT,
                    bits: i64::try_from(n).ok()?,
                };
                return Some(1);
            }
            _ => return None,
        };
        *frame.get_mut(dst as usize)? = self.pack(Cell::input(field)?)?;
        Some(1)
    }
}

pub(super) unsafe extern "C" fn project(
    view: *mut View<'_, '_>,
    frame: *mut Slot,
    pc: usize,
    id: usize,
) -> i64 {
    // SAFETY: only the generated projection call below the live run()
    // borrows these disjoint regions. Frame starts at a checked window,
    // with one extra slot after its values reserved for the return label.
    let view = unsafe { &mut *view };
    let frame = unsafe { std::slice::from_raw_parts_mut(frame, view.t.width) };
    view.project(frame, pc, id).unwrap_or(0)
}

impl Kernel {
    pub(super) fn run(
        &self,
        t: &Template,
        p: &Program,
        remaining: usize,
        inputs: &Inputs<'_>,
    ) -> Option<Completed> {
        if !std::ptr::eq(self.owner.as_ptr(), t) {
            return None;
        }
        let mut view = View {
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
        let mut result = [remaining as i64, inputs.state, 0, 0, 0];
        type Entry = unsafe extern "C" fn(
            *mut View<'_, '_>,
            *mut Slot,
            *const Slot,
            *const Slot,
            *const *mut Slot,
            *mut i64,
        ) -> i64;
        // SAFETY: code::compile generates this exact native ABI on 64-bit
        // hosts. This module is pinned and tied to t by weak identity.
        // Only whole frames are pushed, with a strict end test. All slot
        // indices are checked against the same width, fixed and link lengths.
        // Only result[0..5] and slots in stack and cells can be written.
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
            )
        };
        if status == 0 {
            return None;
        }
        let [tag, bits, state, requests, steps] = result;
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
        Some(Completed {
            steps: steps as usize,
            exit,
            cells: updates,
            requests: requests as usize,
            state,
        })
    }
}
