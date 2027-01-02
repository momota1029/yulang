// One logical ID per value, including unmaterialized columns. Only a
// template is shared. A write gets its own slot in this graph.
use super::{Base, Bound, Id, Port, ports::Ports};
use std::{
    ops::{Index, IndexMut},
    sync::LazyLock,
};

const ALL: bool = false;
const SEEDS: usize = 6;
static TEMPLATES: LazyLock<[Port; SEEDS]> = LazyLock::new(|| {
    let mut values = [Port::default(); SEEDS];
    for (i, b) in [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float]
        .into_iter()
        .enumerate()
    {
        values[i + 1].lower = Bound::scalar(b);
    }
    values
});
fn template(b: Bound) -> Option<usize> {
    let atom = b.scalars.sole_atom()?;
    if b != Bound::scalar(atom) {
        return None;
    }
    Some(match atom {
        Base::Int => 1,
        Base::Bool => 2,
        Base::Str => 3,
        Base::Rat => 4,
        Base::Float => 5,
    })
}

#[derive(Clone)]
pub(super) struct Values {
    dense: Ports<Port>,
    // IDs below pivot retain their original indices. For the rest,
    // offsets below SEEDS are templates; others name a private slot.
    pivot: usize,
    offsets: Vec<usize>,
}
impl Default for Values {
    fn default() -> Self {
        Self {
            dense: Ports::default(),
            pivot: usize::MAX,
            offsets: Vec::new(),
        }
    }
}
impl Values {
    pub(super) fn clear(&mut self) {
        self.dense.clear();
        self.pivot = usize::MAX;
        self.offsets.clear();
    }
    pub(super) fn len(&self) -> usize {
        if self.pivot == usize::MAX {
            self.dense.len()
        } else {
            self.pivot + self.offsets.len()
        }
    }
    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(super) fn enable_reuse(&mut self) {
        self.dense.enable_reuse()
    }
    fn defer(&mut self, seed: usize) {
        if self.pivot == usize::MAX {
            self.pivot = self.dense.len();
        }
        self.offsets.push(seed);
    }
    fn append(&mut self, value: Port) {
        if self.pivot != usize::MAX {
            self.offsets.push(self.dense.len() + SEEDS);
        }
        self.dense.push(value);
    }
    // Only Graph::port supplies an empty slot.
    pub(super) fn push(&mut self, value: Port) {
        if ALL {
            self.defer(0);
        } else {
            self.append(value);
        }
    }
    pub(super) fn literal(&mut self, lower: Bound, column: bool) {
        if (ALL || column)
            && let Some(seed) = template(lower)
        {
            self.defer(seed);
        } else {
            self.append(Port {
                lower,
                ..Port::default()
            });
        }
    }
    pub(super) fn iter(
        &self,
    ) -> impl ExactSizeIterator<Item = &Port> + DoubleEndedIterator + Clone {
        (0..self.len()).map(|i| &self[i])
    }
    fn pack(&mut self) {
        if self.pivot == usize::MAX {
            return;
        }
        let mut values = self.dense.empty_buffer();
        values.extend(self.iter().copied());
        self.dense = values;
        self.pivot = usize::MAX;
        self.offsets.clear();
    }
    pub(super) fn iter_mut(&mut self) -> std::slice::IterMut<'_, Port> {
        self.pack();
        self.dense.iter_mut()
    }
    pub(super) fn get(&self, i: Id) -> Option<&Port> {
        (i < self.len()).then(|| &self[i])
    }
    pub(super) fn truncate(&mut self, n: usize) {
        if n < self.len() {
            self.pack();
            self.dense.truncate(n);
        }
    }
    #[cfg(test)]
    pub(super) fn as_ptr(&self) -> *const Port {
        self.dense.as_ptr()
    }
}
impl Index<Id> for Values {
    type Output = Port;
    #[inline]
    fn index(&self, i: Id) -> &Port {
        if i < self.pivot {
            return &self.dense[i];
        }
        let k = self.offsets[i - self.pivot];
        if k < SEEDS {
            &TEMPLATES[k]
        } else {
            &self.dense[k - SEEDS]
        }
    }
}
impl IndexMut<Id> for Values {
    #[inline]
    fn index_mut(&mut self, i: Id) -> &mut Port {
        if i < self.pivot {
            return &mut self.dense[i];
        }
        let k = &mut self.offsets[i - self.pivot];
        if *k < SEEDS {
            let seed = *k;
            *k = self.dense.len() + SEEDS;
            self.dense.push(TEMPLATES[seed]);
        }
        &mut self.dense[*k - SEEDS]
    }
}
