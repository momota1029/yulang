//! Return a scratch row to the kernel. The header holds the chosen arm
//! and the pair (input handle, site). It precedes at most one payload
//! and sixteen fields. DATA slots are ordinals, never guest pointers.
use super::*;

pub(super) const ROW: usize = 18;

// A positional tuple can reuse its parent's ordinal. This bit is
// part of the replay key, never a tag on a Rust pointer.
pub(super) const PAYLOAD: usize = run::MAX_VALUES;
const _: () = assert!(PAYLOAD.is_power_of_two() && PAYLOAD <= 1 << 18);

pub(super) fn tuple_id(owner: usize) -> i64 {
    (owner | PAYLOAD) as i64
}

fn lookup<'a>(data: &[&'a V], id: usize) -> Option<Handle<'a>> {
    let owner = Handle::Value(*data.get(id & !PAYLOAD)?);
    if id & PAYLOAD == 0 {
        return Some(owner);
    }
    let (_, Some(payload)) = owner.variant()? else {
        return None;
    };
    payload.fields()?;
    Some(payload)
}

pub(super) struct View<'p, 'a, 's> {
    pub(super) p: &'p Program,
    pub(super) t: &'p Template,
    pub(super) arms: &'p [Vec<Alternative>],
    pub(super) record: Option<&'s mut Trace>,
    pub(super) calls: usize,
    pub(super) row: [Slot; ROW],
    pub(super) data: SmallVec<[&'a V; 64]>,
}

impl<'a> View<'_, 'a, '_> {
    pub(super) fn pack(&mut self, x: Cell<'a>) -> Option<Slot> {
        match x {
            Cell::Scalar(w) => Slot::scalar(w),
            Cell::Data(v) if self.data.len() < run::MAX_VALUES => {
                let bits = self.data.len() as i64;
                self.data.push(v);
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
        let value = lookup(&self.data, id)?;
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
                        self.row[1] = if arm.unpack.is_some() || payload.fields().is_some() {
                            Slot {
                                tag: DATA,
                                bits: tuple_id(id),
                            }
                        } else {
                            self.pack(payload.cell()?)?
                        };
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

#[test]
fn an_ordinal_can_address_its_tuple_but_never_a_scalar_or_another_node() {
    let tag = super::super::tests::link_tag();
    let compact = V::tagged_fields(tag.clone(), smallvec::smallvec![V::Small(1), V::Unit]);
    let legacy = V::tagged(tag.clone(), Some(V::tuple(vec![V::Small(2), V::Unit])));
    let unary = V::tagged(tag, Some(V::Small(3)));
    let data = [&compact, &legacy, &unary];
    for i in 0..2 {
        assert!(lookup(&data, i).unwrap().fields().is_none());
        let tuple = lookup(&data, tuple_id(i) as usize).unwrap();
        assert!(tuple.variant().is_none());
        assert!(matches!(tuple.fields().unwrap()[0],V::Small(x) if x == i as i64 + 1));
    }
    assert!(lookup(&data, tuple_id(2) as usize).is_none());
    assert!(lookup(&data, tuple_id(3) as usize).is_none());
    assert!(lookup(&data, usize::MAX).is_none());
}
