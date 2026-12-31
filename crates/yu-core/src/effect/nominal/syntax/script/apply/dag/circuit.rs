//! ProductCircuit. A coordinate is local to one checked signature.
//! Rows are in dependency order. Equality of two argument values never
//! identifies their coordinates.
use super::*;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Slot {
    Input(usize),
    Tuple(usize),
}

impl Slot {
    fn read<T: Clone>(self, input: &[T], rows: &[T]) -> T {
        match self {
            Self::Input(i) => input[i].clone(),
            Self::Tuple(i) => rows[i].clone(),
        }
    }
}

type Row = Rc<[Slot]>;

pub(super) struct Projection {
    rows: Vec<Row>,
    root: Slot,
}

impl Projection {
    // Code.substitution. The same fold composes a child, supplies the
    // actual values, or tracks the origin of a private scalar result.
    pub(super) fn apply<T: Clone>(&self, input: &[T], mut pack: impl FnMut(Vec<T>) -> T) -> T {
        let Slot::Tuple(last) = self.root else {
            return self.root.read(input, &[]);
        };
        // Only predecessors need storage. In particular a flat product
        // needs no table, and the result never has to be cloned.
        let mut eval =
            |row: &Row, rows: &[T]| pack(row.iter().map(|slot| slot.read(input, rows)).collect());
        let mut rows = Vec::with_capacity(last);
        for fields in &self.rows[..last] {
            rows.push(eval(fields, &rows));
        }
        eval(&self.rows[last], &rows)
    }

    pub(super) fn read(&self, input: &[Data]) -> Data {
        self.apply(input, |fields| Data::Tuple(fields.into()))
    }

    // One symbolic product can correspond to several distinct actual
    // products and conversely. Match the pair before skipping descendants.
    pub(super) fn verify(
        &self,
        d: &Driver<'_>,
        inputs: &[Data],
        value: &mut Data,
        kinds: &[&Shape],
    ) -> Option<()> {
        #[cfg(test)]
        tests::MAX_ROWS.update(|n| n.max(self.rows.len()));
        let mut seen = rustc_hash::FxHashSet::default();
        let mut work: smallvec::SmallVec<[_; 8]> = smallvec::smallvec![(self.root, &*value)];
        while let Some((slot, actual)) = work.pop() {
            match (slot, actual) {
                (Slot::Tuple(i), Data::Tuple(fields)) => {
                    let row = &self.rows[i];
                    if row.len() != fields.len() {
                        return None;
                    }
                    if self.rows.len() == 1 || seen.insert((i, Rc::as_ptr(fields))) {
                        work.extend(row.iter().copied().zip(fields.iter()));
                    }
                }
                (Slot::Input(i), _)
                    if same_leaf(&inputs[i], actual)
                        && Shape::atom(d, actual).as_ref() == Some(kinds[i]) => {}
                _ => return None,
            }
        }
        drop(work);
        // Keep the first success compact too. Otherwise a chain of
        // duplications would retain every intermediate unshared result.
        if seen.len() > self.rows.len() {
            *value = self.read(inputs);
        }
        Some(())
    }
}

#[derive(Default)]
pub(super) struct Builder {
    rows: Vec<Row>,
    keys: FxHashMap<Row, usize>,
}

impl Builder {
    pub(super) fn tuple(&mut self, fields: Vec<Slot>) -> Slot {
        // Delay the hash table until a second distinct row. Forwarding
        // a flat tuple often names the same row at every substitution.
        match self.rows.as_slice() {
            [] => (),
            [first] if **first == fields[..] => return Slot::Tuple(0),
            [first] => {
                self.keys.insert(first.clone(), 0);
            }
            _ => {
                if let Some(&index) = self.keys.get(fields.as_slice()) {
                    return Slot::Tuple(index);
                }
            }
        }
        let index = self.rows.len();
        let row: Row = fields.into();
        if index != 0 {
            self.keys.insert(row.clone(), index);
        }
        self.rows.push(row);
        Slot::Tuple(index)
    }

    pub(super) fn fields(&self, slot: Slot) -> Option<&[Slot]> {
        let Slot::Tuple(i) = slot else { return None };
        Some(&self.rows[i])
    }

    pub(super) fn call(&mut self, child: &Projection, args: &[Slot]) -> Slot {
        child.apply(args, |fields| self.tuple(fields))
    }

    // An ignored argument or a field selection can discard most of the
    // expression. Keep the frame check, but publish only reachable rows.
    pub(super) fn finish(self, root: Slot) -> Projection {
        let Slot::Tuple(last) = root else {
            return Projection {
                rows: Vec::new(),
                root,
            };
        };
        if last == 0 {
            let mut rows = self.rows;
            rows.truncate(1);
            return Projection { rows, root };
        }
        let mut live = vec![false; last + 1];
        live[last] = true;
        for i in (0..=last).rev() {
            if live[i] {
                for field in self.rows[i].iter() {
                    if let Slot::Tuple(j) = *field {
                        live[j] = true;
                    }
                }
            }
        }
        drop(self.keys);
        if live.iter().all(|&keep| keep) {
            let mut rows = self.rows;
            rows.truncate(last + 1);
            return Projection { rows, root };
        }
        let mut remap = Vec::with_capacity(live.len());
        let mut rows = Vec::new();
        for (mut row, keep) in self.rows.into_iter().zip(live) {
            remap.push(rows.len());
            if keep {
                for field in Rc::make_mut(&mut row) {
                    if let Slot::Tuple(i) = field {
                        *i = remap[*i];
                    }
                }
                rows.push(row);
            }
        }
        Projection {
            rows,
            root: Slot::Tuple(remap[last]),
        }
    }
}

#[test]
fn composition_discards_unused_rows_and_keeps_doubling_shared() {
    let mut child = Builder::default();
    let pair = child.tuple(vec![Slot::Input(1), Slot::Input(0)]);
    let child = child.finish(pair);
    let mut builder = Builder::default();
    let unused = builder.tuple(vec![Slot::Input(0)]);
    let mut root = builder.call(&child, &[Slot::Input(1), Slot::Input(0)]);
    builder.tuple(vec![unused, root]);
    for _ in 0..32 {
        root = builder.call(&child, &[root, root]);
    }
    let plan = builder.finish(root);
    assert_eq!(plan.rows.len(), 33);
    let mut data = plan.read(&[
        Data::literal(Value::Bit(true)),
        Data::literal(Value::Bit(false)),
    ]);
    for _ in 0..32 {
        let Data::Tuple(fields) = data else { panic!() };
        let [Data::Tuple(left), Data::Tuple(right)] = fields.as_ref() else {
            panic!()
        };
        assert!(Rc::ptr_eq(left, right));
        data = fields[0].clone();
    }
    let Data::Tuple(fields) = data else { panic!() };
    assert!(same_leaf(&fields[0], &Data::literal(Value::Bit(true))));
    assert!(same_leaf(&fields[1], &Data::literal(Value::Bit(false))));
}

#[test]
fn forwarding_one_row_never_needs_an_index() {
    let mut builder = Builder::default();
    let first = builder.tuple(vec![Slot::Input(0), Slot::Input(1)]);
    let mut child = Builder::default();
    let root = child.tuple(vec![Slot::Input(0), Slot::Input(1)]);
    let plan = child.finish(root);
    assert!(matches!(
        builder.call(&plan, &[Slot::Input(0), Slot::Input(1)]),
        Slot::Tuple(0)
    ));
    assert_eq!(builder.keys.capacity(), 0);
    let second = builder.tuple(vec![Slot::Input(1), Slot::Input(0)]);
    assert_eq!(builder.tuple(vec![Slot::Input(0), Slot::Input(1)]), first);
    assert_eq!(builder.tuple(vec![Slot::Input(1), Slot::Input(0)]), second);
    let result = builder.finish(first);
    assert_eq!(result.rows.len(), 1);
}
