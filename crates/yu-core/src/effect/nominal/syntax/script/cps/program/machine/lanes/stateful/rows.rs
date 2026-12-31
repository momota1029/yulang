//! One mutable flat list, with small integer fields in a single nominal
//! layout. Pack private fixed-width rows for this invocation only. In
//! particular two entries may point to the very same immutable structure.
use super::*;
use value::{Elements, Sequence};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Table {
    pub place: Place,
    pub layout: usize,
}

pub(super) type Fields = [Slot; MAX_ARRAYS];
pub(super) type Writes = SmallVec<[(Slot, Fields); 2]>;

pub(super) fn layout(p: &Program, v: &V) -> Option<usize> {
    let V::List(0, items) = v else { return None };
    let Sequence::Flat(xs, Elements::Plain) = &**items else {
        return None;
    };
    let V::Struct(first, false) = xs.front()? else {
        return None;
    };
    if !(1..=MAX_ARRAYS).contains(&first.layout.keys.len()) {
        return None;
    }
    p.layouts.iter().position(|l| Arc::ptr_eq(l, &first.layout))
}

impl Table {
    pub(super) fn run(
        self,
        p: &Program,
        v: &mut V,
        plan: &Plan,
        window: &mut Window,
        report: &mut Report,
    ) -> Option<usize> {
        let layout = p.layouts.get(self.layout)?;
        match layout.keys.len() {
            1 => run::<1>(layout, v, plan, window, report),
            2 => run::<2>(layout, v, plan, window, report),
            3 => run::<3>(layout, v, plan, window, report),
            4 => run::<4>(layout, v, plan, window, report),
            _ => None,
        }
    }
}

// Choose a width once per invocation. The interpreter can then load
// every projected field with one address calculation and bounds check.
fn run<const N: usize>(
    layout: &Arc<Structure>,
    v: &mut V,
    plan: &Plan,
    window: &mut Window,
    _report: &mut Report,
) -> Option<usize> {
    let V::List(0, owner) = v else { return None };
    let Sequence::Flat(xs, Elements::Plain) = &**owner else {
        return None;
    };
    // Bound the work before a possible early exit. Do not pack
    // a huge input merely to touch a few elements.
    if xs.is_empty() || xs.len() > window.len.min(16384) {
        return None;
    }
    let mut data = Vec::with_capacity(xs.len());
    for entry in xs {
        let V::Struct(row, false) = entry else {
            return None;
        };
        if !Arc::ptr_eq(&row.layout, layout) || row.fields.len() != N {
            return None;
        }
        let mut packed = [0; N];
        for (word, field) in packed.iter_mut().zip(&row.fields) {
            let V::Small(n) = field else { return None };
            *word = *n;
        }
        data.push(packed);
    }
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    let done = native::table::run(plan, window, &mut data, _report);
    #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
    let done = portable::run::<false>(plan, window, &mut data, 0..window.len);
    if done != 0 && plan.exits.iter().any(|exit| !exit.rows.is_empty()) {
        let Sequence::Flat(xs, _) = Rc::make_mut(owner) else {
            unreachable!()
        };
        for (entry, packed) in xs.iter_mut().zip(&data) {
            let V::Struct(row, _) = entry else {
                unreachable!()
            };
            if row
                .fields
                .iter()
                .zip(packed)
                .all(|(field, word)| matches!(field, V::Small(n) if n == word))
            {
                continue;
            }
            for (field, &word) in Rc::make_mut(row).fields.iter_mut().zip(packed) {
                *field = V::Small(word);
            }
        }
    }
    Some(done)
}

impl<const N: usize> portable::Storage for Vec<[i64; N]> {
    #[inline]
    fn lookup(&self, bank: &mut Bank, dst: Slot, which: Slot, index: i64) -> Option<()> {
        debug_assert_eq!(which, 0);
        let row = self.get(usize::try_from(index).ok()?)?;
        bank[dst as usize..][..N].copy_from_slice(row);
        Some(())
    }

    #[inline]
    fn commit(&mut self, bank: &mut Bank, exit: &Exit) -> Option<()> {
        // RowCommits.staged. Read every destination before publishing
        // any change. Keep the common small batches in registers.
        let index = |key: Slot| usize::try_from(bank[key as usize]).ok();
        let row = |fields: &Fields| std::array::from_fn(|i| bank[fields[i] as usize]);
        match exit.rows.as_ref() {
            [] => (),
            [(i, fields)] => *self.get_mut(index(*i)?)? = row(fields),
            [(i, x), (j, y)] => {
                let (a, b) = (index(*i)?, index(*j)?);
                if a >= self.len() || b >= self.len() {
                    return None;
                }
                self[a] = row(x);
                self[b] = row(y);
            }
            writes => {
                for &(key, _) in writes {
                    self.get(index(key)?)?;
                }
                for (key, fields) in writes {
                    self[bank[*key as usize] as usize] = row(fields);
                }
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests;
