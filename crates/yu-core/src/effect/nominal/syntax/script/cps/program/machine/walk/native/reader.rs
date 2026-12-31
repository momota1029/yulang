//! Return a scratch row to the kernel. The header holds the chosen arm
//! and the pair (input handle, site). It precedes at most one payload
//! and sixteen fields. DATA slots are ordinals, never guest pointers.
use super::*;

pub(super) const ROW: usize = 18;

pub(super) struct View<'p, 'a, 's> {
    pub(super) p: &'p Program,
    pub(super) t: &'p Template,
    pub(super) arms: &'p [Vec<Alternative>],
    pub(super) record: Option<&'s mut Trace>,
    pub(super) calls: usize,
    pub(super) row: [Slot; ROW],
    pub(super) data: SmallVec<[Handle<'a>; 32]>,
}

impl<'a> View<'_, 'a, '_> {
    pub(super) fn pack(&mut self, x: Cell<'a>) -> Option<Slot> {
        match x {
            Cell::Scalar(w) => Slot::scalar(w),
            _ if self.data.len() < run::MAX_VALUES => {
                let bits = self.data.len() as i64;
                self.data.push(x.handle()?);
                Some(Slot { tag: DATA, bits })
            }
            _ => None,
        }
    }

    fn unpack(&mut self, start: usize, value: Handle<'a>, n: u16) -> Option<usize> {
        let fields = value.fields()?;
        if fields.len() != n as usize || start + fields.len() > ROW {
            return None;
        }
        for (i, field) in fields.iter().enumerate() {
            self.row[start + i] = self.pack(Cell::input(field)?)?;
        }
        Some(start + fields.len())
    }

    fn read(&mut self, pc: usize, id: usize) -> Option<(i64, usize)> {
        let value = *self.data.get(id)?;
        match (*self.t.code.get(pc)?, value) {
            (Step::Case(..), v) => {
                let (tag, payload) = v.variant()?;
                for (i, &arm) in self.arms.get(pc)?.iter().enumerate() {
                    if tag.name != self.p.cases.get(arm.key as usize)?.name {
                        continue;
                    }
                    let mut len = 1;
                    if arm.payload.is_some() {
                        let payload = payload?;
                        self.row[1] = self.pack(payload.cell()?)?;
                        len = 2;
                        if let Some((_, n)) = arm.unpack {
                            len = self.unpack(2, payload, n)?;
                        }
                    }
                    return Some((i as i64 + 1, len));
                }
                Some((-1, 1))
            }
            (Step::Unpack(_, _, n), v) => Some((1, self.unpack(1, v, n)?)),
            (Step::Item(_, i, _), v) => {
                self.row[1] = self.pack(Cell::input(v.fields()?.get(i)?)?)?;
                Some((1, 2))
            }
            (Step::Length(..), Handle::Value(v)) => {
                self.row[1] = Slot {
                    tag: INT,
                    bits: primitive::length(v.text().ok()?).try_into().ok()?,
                };
                Some((1, 2))
            }
            _ => None,
        }
    }
}

pub(super) unsafe extern "C" fn project(
    view: *mut View<'_, '_, '_>,
    pc: usize,
    id: usize,
) -> *const Slot {
    // SAFETY: only the synchronous kernel calls this. No previous
    // scratch row is live when a new read reborrows this view.
    let view = unsafe { &mut *view };
    view.calls += 1;
    let Some((status, len)) = view.read(pc, id) else {
        return std::ptr::null();
    };
    view.row[0] = Slot {
        tag: status,
        bits: ((id << 8) | pc) as i64,
    };
    if let Some(trace) = &mut view.record {
        trace.record(id, &view.row[..len]);
    }
    view.row.as_ptr()
}
