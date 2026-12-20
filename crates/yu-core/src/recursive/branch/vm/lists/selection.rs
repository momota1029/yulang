//! SelectedRows.summary_spec. Each selection owns a view of the frozen
//! key column. Only a consumer that asks for the indices forces the cache.
use super::{List, Node, OnceCell, Packed, Rc};
use std::ops::Deref;

pub(super) enum Words {
    Stored(Packed<i64>),
    Selected(Box<Selection>),
}

pub(in super::super) struct Selection {
    keys: Keys,
    count: usize,
    pub(in super::super) required: usize,
    cache: OnceCell<Packed<i64>>,
}

enum Keys {
    Int(Packed<i64>, i64, Comparison),
    Float(Packed<f64>, f64, Comparison),
}

#[derive(Clone, Copy)]
pub(in super::super) enum Comparison {
    Less,
    Greater,
    Equal,
}

impl Comparison {
    #[inline]
    pub(in super::super) fn matches<T: PartialOrd>(self, x: T, cutoff: T) -> bool {
        match self {
            Self::Less => x < cutoff,
            Self::Greater => x > cutoff,
            Self::Equal => x == cutoff,
        }
    }
}

impl List {
    pub(in super::super) fn select_rows(
        &self,
        n: usize,
        cmp: Comparison,
        cutoff: super::Value,
    ) -> Option<Self> {
        if n == 0 {
            return Some(Self::default());
        }
        i64::try_from(n - 1).ok()?;
        let keys = match (self.0.as_deref()?, cutoff) {
            (Node::Ints(xs), super::Value::Num(k)) if n <= xs.len() => {
                Keys::Int(xs.part(0..n), i64::try_from(k).ok()?, cmp)
            }
            (Node::Floats(xs), super::Value::Float(k)) if n <= xs.len() => {
                Keys::Float(xs.part(0..n), f64::from_bits(k), cmp)
            }
            _ => return None,
        };
        let (count, required) = keys.from(0).fold((0, 0), |(c, _), i| (c + 1, i + 1));
        if count == 0 {
            return Some(Self::default());
        }
        let rows = Selection {
            keys,
            count,
            required,
            cache: OnceCell::new(),
        };
        Some(Self(Some(Rc::new(Node::Ints(Words::Selected(Box::new(
            rows,
        )))))))
    }

    pub(in super::super) fn selected(&self) -> Option<&Selection> {
        let Node::Ints(Words::Selected(rows)) = self.0.as_deref()? else {
            return None;
        };
        Some(rows)
    }
}

impl Keys {
    fn from(&self, start: usize) -> impl Iterator<Item = usize> + '_ {
        let len = match self {
            Self::Int(xs, ..) => xs.len(),
            Self::Float(xs, ..) => xs.len(),
        };
        (start..len).filter(move |&i| match self {
            Self::Int(xs, k, cmp) => cmp.matches(xs[i], *k),
            Self::Float(xs, k, cmp) => cmp.matches(xs[i], *k),
        })
    }
}

impl Selection {
    // Sequential offsets point into the source column. On a cursor
    // miss, a nonzero offset instead counts accepted rows.
    pub(super) fn walk(&self, offset: usize, resume: bool) -> Option<usize> {
        if resume || offset == 0 {
            self.keys.from(offset).next()
        } else {
            usize::try_from(*self.materialize().get(offset)?).ok()
        }
    }

    pub(in super::super) fn indices(&self) -> impl Iterator<Item = usize> + '_ {
        #[cfg(test)]
        {
            let (a, b) = COUNTS.get();
            COUNTS.set((a + 1, b));
        }
        self.keys.from(0)
    }

    fn materialize(&self) -> &Packed<i64> {
        self.cache.get_or_init(|| {
            #[cfg(test)]
            {
                let (a, b) = COUNTS.get();
                COUNTS.set((a, b + 1));
            }
            let mut out = Vec::with_capacity(self.count);
            out.extend(self.keys.from(0).map(|i| i as i64));
            Packed::new(out)
        })
    }
}

impl Words {
    pub(super) fn len(&self) -> usize {
        match self {
            Self::Stored(xs) => xs.len(),
            Self::Selected(rows) => rows.count,
        }
    }
}

impl Deref for Words {
    type Target = Packed<i64>;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Stored(xs) => xs,
            Self::Selected(rows) => rows.materialize(),
        }
    }
}

// Distinguish a fused scan from falling back to the same values.
#[cfg(test)]
thread_local! {
    static COUNTS: std::cell::Cell<(usize,usize)> = const { std::cell::Cell::new((0,0)) };
}

#[cfg(test)]
impl super::super::Step {
    pub(crate) fn selected_counts<T>(f: impl FnOnce() -> T) -> (T, (usize, usize)) {
        let old = COUNTS.replace((0, 0));
        let result = f();
        (result, COUNTS.replace(old))
    }
}
