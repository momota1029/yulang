//! ScriptBatches.column_exact. One flattened column is both the result
//! and its exact key. No source list, slice owner or row boundary is kept.
use super::{List, Memo, Value};
use std::collections::HashMap;

const MAX_SLOTS: usize = 128;
const MAX_ITEMS: usize = 65_536;

#[derive(Default)]
pub(crate) struct Columns {
    entries: HashMap<usize, List>,
    items: usize,
    pub(crate) reused: usize,
}

pub(super) fn concat<'a>(
    slot: usize,
    rows: &[usize],
    list: impl Fn(usize) -> Option<&'a List>,
    memo: Option<&mut Memo>,
) -> Option<List> {
    let mut packed = false;
    let len = rows.iter().try_fold(0usize, |n, &i| {
        let xs = list(i)?;
        packed |= matches!(
            xs.0.as_deref(),
            Some(super::Node::Floats(_) | super::Node::Ints(_))
        );
        n.checked_add(xs.len())
    })?;
    // Preserve sharing for wide rows, large numbers and unbounded data.
    // In particular, never flatten a large list for each occurrence of it.
    let join = || {
        rows.iter()
            .try_fold(List::default(), |xs, &i| xs.append(list(i)?))
    };
    if len == 0 {
        return Some(List::default());
    }
    if packed || len > MAX_ITEMS || len > rows.len().saturating_mul(32) {
        return join();
    }
    // The length pass checked every source. A hit still reads this run's
    // values, including outputs of handlers, in their original order.
    let values = || {
        rows.iter()
            .flat_map(|&i| list(i).unwrap().chunks().flatten())
    };
    let mut cache = memo.map(|m| &mut m.columns);
    if let Some(c) = &mut cache
        && let Some(old) = c.entries.get(&slot)
        && old.len() == len
        && old.slice().iter().eq(values())
    {
        c.reused += 1;
        return Some(old.clone());
    }
    let mut flat = Vec::with_capacity(len);
    for v in values() {
        match v {
            Value::Bit(_) => (),
            Value::Num(n) if n.bits() <= 64 => (),
            Value::Text(t) if t.len() <= 256 => (),
            _ => return join(),
        }
        flat.push(v.clone());
    }
    let result = List::leaf(flat);
    if let Some(c) = cache {
        if let Some(old) = c.entries.remove(&slot) {
            c.items -= old.len();
        }
        if c.entries.len() < MAX_SLOTS && c.items + len <= MAX_ITEMS {
            c.items += len;
            c.entries.insert(slot, result.clone());
        }
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::vm::lists::Node;
    use std::rc::Rc;

    #[test]
    fn exact_values_allow_new_boundaries_but_never_a_stale_cell() {
        let a = Value::Bit(true);
        let b = Value::Num(1.into());
        let c = Value::Text("末".into());
        let mut memo = Memo::default();
        let mut run =
            |rows: &[List]| concat(7, &[0, 1, 2], |i| rows.get(i), Some(&mut memo)).unwrap();
        let first = run(&[
            List::one(a.clone()),
            List::one(b.clone()),
            List::one(c.clone()),
        ]);
        let same = run(&[
            List::leaf(vec![a.clone(), b.clone()]),
            List::default(),
            List::one(c.clone()),
        ]);
        assert!(Rc::ptr_eq(
            first.0.as_ref().unwrap(),
            same.0.as_ref().unwrap()
        ));
        let changed = run(&[
            List::one(b.clone()),
            List::one(a.clone()),
            List::one(c.clone()),
        ]);
        assert_eq!(changed.slice(), &[b, a, c]);
        assert_eq!(memo.columns.reused, 1);
        assert_eq!(memo.columns.items, 3);
    }

    #[test]
    fn a_small_slice_does_not_pin_its_owner_and_wide_rows_still_share() {
        let mut memo = Memo::default();
        let huge = List::leaf(vec![Value::Bit(true); 4096]);
        let view = huge.trim(4094, 0).unwrap();
        let small = concat(1, &[0; 3], |_| Some(&view), Some(&mut memo)).unwrap();
        assert_eq!(small.len(), 6);
        assert!(matches!(small.0.as_deref(), Some(Node::Leaf(c)) if c.items.len() == 6));
        let wide = concat(1, &[0; 3], |_| Some(&huge), Some(&mut memo)).unwrap();
        assert!(matches!(wide.0.as_deref(), Some(Node::Link { .. })));
        assert_eq!(memo.columns.items, 6);
        for i in 0..MAX_SLOTS + 3 {
            concat(i, &[0; 3], |_| Some(&view), Some(&mut memo)).unwrap();
        }
        assert_eq!(memo.columns.entries.len(), MAX_SLOTS);
    }
}
