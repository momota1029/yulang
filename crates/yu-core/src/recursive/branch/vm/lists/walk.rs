//! A cursor is an optional acceleration of a pure lookup. After a loop
//! restart or resumption, check both identity and index. On a miss, seek
//! directly to the requested leaf and rebuild the pending right branches.
use super::{List, Node, Value};
use rustc_hash::FxHashMap;
use std::rc::{Rc, Weak};

#[derive(Default)]
pub(in super::super) struct Walks {
    walks: FxHashMap<usize, Cursor>,
    offsets: FxHashMap<(usize, usize), Offsets>,
    seeks: Vec<Seek>,
    vectors: Vec<(Weak<Node>, List)>,
}

// An entry never owns the root, payload or a handler snapshot. While
// the weak reference lives its allocation address cannot be recycled.
#[derive(Default)]
struct Seek {
    root: Weak<Node>,
    index: usize,
    slot: usize,
    leaf: Weak<Node>,
    offset: usize,
}

#[derive(Default)]
struct Offsets {
    root: Weak<Node>,
    next: usize,
    start: usize,
}

impl Walks {
    // A repeated vec/mat conversion can reuse its immutable binary64 column.
    // Keep only eight results (at most 256 KiB), never their input trees.
    // Width checks still run for every matrix. Identity includes the slice
    // boundaries, and a weak key prevents ABA across cuts and resumptions.
    pub(super) fn vector(&mut self, slot: usize, xs: &List) -> Option<List> {
        const SLOTS: usize = 8;
        let Some(root) = &xs.0 else {
            return Some(List::default());
        };
        if !matches!(root.as_ref(), Node::Link { len: 8..=4096, .. }) {
            return xs.packed();
        }
        if self.vectors.is_empty() {
            self.vectors.resize_with(SLOTS, Default::default);
        }
        let entry = &mut self.vectors[slot % SLOTS];
        if entry.0.as_ptr() == Rc::as_ptr(root) {
            return Some(entry.1.clone());
        }
        let result = xs.packed()?;
        *entry = (Rc::downgrade(root), result.clone());
        Some(result)
    }

    pub(super) fn read(&mut self, slot: usize, xs: &List, i: usize) -> Option<Value> {
        const SIZE: usize = 256;
        let root = xs.0.as_ref()?;
        if !matches!(root.as_ref(), Node::Link { len: 32.., flat, .. } if flat.get().is_none()) {
            let (leaf, offset) = xs.seek(i)?;
            return leaf.read(offset);
        }
        if self.seeks.is_empty() {
            self.seeks.resize_with(SIZE, Seek::default);
        }
        let address = Rc::as_ptr(root);
        let bucket = |index: usize| (index ^ (address.addr() >> 4)) % SIZE;
        // Repeated indexing of consecutive rows in an append chain
        // otherwise starts at the root on every row. Keep sparse reads
        // cheap until the same instruction reads consecutive indices.
        // Unrelated reads of adjacent fields (e.g. font metrics) would
        // otherwise keep rebuilding the pending path at each field.
        if i > 0 {
            if let Some(cursor) = self.walks.get_mut(&slot)
                && cursor.next == i
                && cursor.root.as_ptr() == address
            {
                return cursor.at(xs, i);
            }
            let prev = &self.seeks[bucket(i - 1)];
            if prev.slot == slot && prev.index == i - 1 && prev.root.as_ptr() == address {
                return self.at(slot, xs, i);
            }
        }
        let entry = &mut self.seeks[bucket(i)];
        if entry.index == i && entry.root.as_ptr() == address {
            // The live root still owns the path we followed.
            return entry.leaf.upgrade()?.read(entry.offset);
        }
        let (leaf, offset) = xs.seek(i)?;
        *entry = Seek {
            root: Rc::downgrade(root),
            index: i,
            slot,
            leaf: Rc::downgrade(leaf),
            offset,
        };
        leaf.read(offset)
    }

    // NestedColumns.boundaries. A forward traversal consumes every
    // length once per destination and depth. On a backward jump or a
    // resumed snapshot, validate the source identity before reusing it.
    pub(super) fn segment(
        &mut self,
        slot: usize,
        depth: usize,
        sizes: &List,
        rows: std::ops::Range<usize>,
    ) -> Option<std::ops::Range<usize>> {
        if rows.end < rows.start || rows.end > sizes.len() {
            return None;
        }
        if rows.end == 0 {
            return Some(0..0);
        }
        let cursor = self.offsets.entry((slot, depth)).or_default();
        let root = sizes.0.as_ref()?;
        if cursor.root.as_ptr() != Rc::as_ptr(root) || rows.start < cursor.next {
            *cursor = Offsets {
                root: Rc::downgrade(root),
                ..Default::default()
            };
        }
        let mut boundary = |stop| {
            let mut offset = cursor.start;
            if let Node::Ints(super::Words::Stored(words)) = root.as_ref() {
                for &n in words.get(cursor.next..stop)? {
                    offset = offset.checked_add(usize::try_from(n).ok()?)?;
                }
            } else {
                for size in sizes.slice().get(cursor.next..stop)? {
                    let Value::Num(n) = size else {
                        return None;
                    };
                    offset = offset.checked_add(usize::try_from(n).ok()?)?;
                }
            }
            cursor.next = stop;
            cursor.start = offset;
            Some(offset)
        };
        Some(boundary(rows.start)?..boundary(rows.end)?)
    }

    pub(super) fn at(&mut self, slot: usize, xs: &List, i: usize) -> Option<Value> {
        self.walks.entry(slot).or_default().at(xs, i)
    }
}

// Do not keep unvisited chunks alive when leaving a loop early.
#[derive(Default)]
struct Cursor {
    root: Weak<Node>,
    pending: Vec<Weak<Node>>,
    next: usize,
    offset: usize,
}

impl Cursor {
    fn advance(&mut self, i: usize, node: &Rc<Node>, offset: usize, len: usize) {
        self.next = i + 1;
        self.offset = 0;
        if offset + 1 < len {
            self.pending.push(Rc::downgrade(node));
            self.offset = offset + 1;
        }
    }

    fn at(&mut self, xs: &List, i: usize) -> Option<Value> {
        let root = xs.0.as_ref()?;
        let resume =
            self.next == i && !self.pending.is_empty() && self.root.as_ptr() == Rc::as_ptr(root);
        let (mut node, mut offset) = if resume {
            (self.pending.pop()?.upgrade()?, self.offset)
        } else {
            self.pending.clear();
            self.root = Rc::downgrade(root);
            (root.clone(), i)
        };
        loop {
            match node.as_ref() {
                Node::One(v) => {
                    self.next = i + 1;
                    self.offset = 0;
                    return Some(v.clone());
                }
                Node::Leaf(items) => {
                    let v = items.get(offset)?.clone();
                    self.advance(i, &node, offset, items.len());
                    return Some(v);
                }
                Node::Fields(fields) => {
                    let v = Value::Text(fields.get(offset)?.into());
                    self.advance(i, &node, offset, fields.len);
                    return Some(v);
                }
                Node::Lines(lines) => {
                    // On a hit, offset is the next byte in this leaf, or
                    // zero when entering a pending right subtree. A seek
                    // supplies a row number instead.
                    let byte = if resume { offset } else { lines.start(offset)? };
                    let (line, next) = lines.step(byte)?;
                    self.next = i + 1;
                    self.offset = next.unwrap_or(0);
                    if next.is_some() {
                        self.pending.push(Rc::downgrade(&node));
                    }
                    return Some(line);
                }
                Node::Ints(super::Words::Selected(rows)) => {
                    let row = rows.walk(offset, resume)?;
                    self.advance(i, &node, row, rows.required);
                    return Some(Value::Num(row.into()));
                }
                Node::Ints(items) => {
                    let v = Value::Num((*items.get(offset)?).into());
                    self.advance(i, &node, offset, items.len());
                    return Some(v);
                }
                Node::Floats(items) => {
                    let v = Value::float(*items.get(offset)?);
                    self.advance(i, &node, offset, items.len());
                    return Some(v);
                }
                Node::Link {
                    left, right, skip, ..
                } => {
                    // On non-local jumps the pending chain can cost more
                    // than the read. Keep a short suffix for ordinary walks.
                    // When the skipped subtree ends, resume from the root.
                    if let Some(s) = skip
                        && s.child.height() >= 32
                        && offset >= s.base
                        && offset - s.base < s.child.len()
                    {
                        self.pending.clear();
                        offset -= s.base;
                        node = s.child.0.as_ref()?.clone();
                        continue;
                    }
                    let n = left.len();
                    let r = right.0.as_ref()?;
                    if offset < n {
                        self.pending.push(Rc::downgrade(r));
                        node = left.0.as_ref()?.clone();
                    } else {
                        offset -= n;
                        node = r.clone();
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fatal::Indexed;

    #[test]
    fn sparse_reads_survive_collisions_switches_and_flattening_without_owning_a_root() {
        let mut reads = Walks::default();
        let start = List::one(Value::Bit(true));
        let mut a = start.clone();
        for _ in 0..12 {
            a = a.append(&a).unwrap();
        }
        let b = List::one(Value::Bit(false)).append(&a).unwrap();
        let weak = Rc::downgrade(b.0.as_ref().unwrap());
        for i in [0, 0, 256, 0, 4095, 4096] {
            assert_eq!(reads.read(0, &b, i).as_ref(), b.get(i));
        }
        assert!(matches!(b.0.as_deref(), Some(Node::Link {flat,..}) if flat.get().is_none()));
        for i in [0, 1, 2030, 4095] {
            for xs in [&a, &b, &b, &a] {
                assert_eq!(reads.read(0, xs, i).as_ref(), xs.get(i));
            }
        }
        let _ = b.slice();
        for i in [0, 256, 256, 4096] {
            assert_eq!(reads.read(0, &b, i).as_ref(), b.get(i));
        }
        drop(b);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn adjacent_fields_at_distinct_sites_share_sparse_reads_without_restarting_a_walk() {
        let mut xs = List::default();
        for i in 0..512 {
            xs = xs.append(&List::one(Value::Num(i.into()))).unwrap();
        }
        let mut walks = Walks::default();
        for start in [18, 104, 18, 33, 104] {
            for field in 0..4 {
                let i = start + field;
                assert_eq!(walks.read(field, &xs, i).as_ref(), xs.get(i));
            }
        }
        assert!(walks.walks.is_empty());
    }

    #[test]
    fn consecutive_indexing_reuses_the_path_but_not_after_a_jump_or_root_change() {
        let mut xs = List::default();
        for i in 0..512 {
            xs = xs.append(&List::one(Value::Num(i.into()))).unwrap();
        }
        let ys = List::one(Value::Bit(false)).append(&xs).unwrap();
        let mut walks = Walks::default();
        for seq in [&xs, &ys, &xs] {
            for i in (0..250).chain([401, 401, 17]).chain(0..512) {
                assert_eq!(walks.read(42, seq, i).as_ref(), seq.get(i));
            }
            assert_eq!(walks.walks[&42].next, 512);
        }
    }

    #[test]
    fn variable_rows_keep_offsets_after_rewind_and_switch() {
        let sizes =
            |ns: [usize; 4]| List::leaf(ns.into_iter().map(|n| Value::Num(n.into())).collect());
        let a = sizes([1, 0, 2, 1]);
        let b = sizes([0, 3, 0, 0]);
        let mut walks = Walks::default();
        for (source, index, expected) in [
            (&a, 0, (0, 1)),
            (&a, 2, (1, 3)),
            (&a, 1, (1, 1)),
            (&b, 2, (3, 3)),
            (&a, 3, (3, 4)),
            (&b, 0, (0, 0)),
        ] {
            assert_eq!(
                walks.segment(0, 0, source, index..index + 1),
                Some(expected.0..expected.1)
            );
        }
    }

    #[test]
    fn a_resumed_walk_can_rewind_jump_or_switch_its_input() {
        let a = List::leaf(vec![Value::Bit(false), Value::Bit(true), Value::Bit(true)]);
        let b = List::leaf(vec![Value::Bit(false)]);
        let l = a.append(&b).unwrap().append(&a).unwrap();
        let r = b.append(&a).unwrap().append(&a).unwrap();
        let mut walk = Cursor::default();
        for xs in [&l, &r, &l] {
            for i in [2, 3, 4, 0, 1, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1] {
                assert_eq!(walk.at(xs, i).as_ref(), xs.get(i));
            }
        }
    }

    #[test]
    fn packed_vectors_follow_the_exact_root_even_after_collisions() {
        let mut walks = Walks::default();
        let short = List::floats(vec![1.0; 7]);
        let column = |x| short.append(&List::one(Value::float(x))).unwrap();
        let a = column(-0.0);
        let b = column(2.0);
        let first = walks.vector(0, &a).unwrap();
        let second = walks.vector(0, &a.clone()).unwrap();
        assert!(Rc::ptr_eq(
            first.0.as_ref().unwrap(),
            second.0.as_ref().unwrap()
        ));
        assert_eq!(walks.vector(8, &b).unwrap().as_floats().unwrap()[7], 2.0);
        assert_eq!(
            walks.vector(0, &a).unwrap().as_floats().unwrap()[7].to_bits(),
            (-0.0f64).to_bits()
        );
        let key = Rc::downgrade(a.0.as_ref().unwrap());
        drop(a);
        assert!(key.upgrade().is_none());
        assert_eq!(
            walks.vector(0, &column(5.0)).unwrap().as_floats().unwrap()[7],
            5.0
        );
    }
}
