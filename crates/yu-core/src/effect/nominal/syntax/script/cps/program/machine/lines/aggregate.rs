//! Execute additive folds directly over a prefix of decimal field pairs.
//! Code selection is per block. Neither the spelling of the source nor
//! particular delimiters, column assignments or thresholds are assumed.
use super::*;

mod select;

impl Plan<'_> {
    pub(super) fn aggregate(&mut self, block: &TextBlock, state: &mut [V]) -> usize {
        let Some(kernel) = select::kernel(self) else {
            return 0;
        };
        let Some(rows) = block.decimal_rows(kernel.separator) else {
            return 0;
        };
        let mut acc = [self.words[0], self.words[1]];
        let mut done = 0;
        for row in rows {
            let Some(rule) = kernel.rules.iter().find(|r| r.region.contains(row)) else {
                // Uncovered regions include the source program's error arms.
                break;
            };
            let Some(next) = rule.step(row, acc, state) else {
                break;
            };
            acc = next;
            done += 1;
        }
        self.words[..2].copy_from_slice(&acc);
        done
    }
}

struct Kernel {
    separator: u8,
    rules: Vec<Rule>,
}

struct Rule {
    region: Region,
    acc: [Input; 2],
    group: Option<(Lookup, [Input; 2])>,
}

#[derive(Clone, Copy)]
struct Lookup {
    cell: usize,
    key: Input,
    dst: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum Input {
    Literal(i64),
    Column(usize),
}

impl Input {
    #[inline]
    fn get(self, row: [i64; 2]) -> i64 {
        match self {
            Self::Literal(n) => n,
            Self::Column(i) => row[i],
        }
    }
}

// The successful decimal scan guarantees both fields are nonnegative.
// Exclusive upper limits use u64 so even i64::MAX is representable.
#[derive(Clone, Copy)]
struct Region {
    low: [u64; 2],
    end: [u64; 2],
}

impl Region {
    #[inline]
    fn contains(self, row: [i64; 2]) -> bool {
        let [a, b] = row.map(|n| n as u64);
        self.low[0] <= a && a < self.end[0] && self.low[1] <= b && b < self.end[1]
    }
}

impl Rule {
    #[inline]
    fn step(&self, row: [i64; 2], acc: [i64; 2], state: &mut [V]) -> Option<[i64; 2]> {
        let add = |[a, b]: [i64; 2], [x, y]: [Input; 2]| {
            Some([a.checked_add(x.get(row))?, b.checked_add(y.get(row))?])
        };
        let next = add(acc, self.acc)?;
        if let Some((lookup, terms)) = self.group {
            let key = usize::try_from(lookup.key.get(row)).ok()?;
            let V::List(0, data) = state.get_mut(lookup.cell)? else {
                return None;
            };
            // The lowering requires a plain list. If another value owns it,
            // the general step performs copy-on-write at its original store.
            let value::Sequence::Flat(items, value::Elements::Plain) = Rc::get_mut(data)? else {
                return None;
            };
            let V::Tuple(fields, false) = items.get_mut(key)? else {
                return None;
            };
            let [V::Small(x), V::Small(y)] = Rc::get_mut(fields)?.as_mut_slice() else {
                return None;
            };
            // Commit only after checking both additions to both pairs.
            // Replacing two words leaves the Plain summary unchanged.
            let [a, b] = add([*x, *y], terms)?;
            *x = a;
            *y = b;
        }
        Some(next)
    }
}
