"""Replace the dense operator table in baseline Rust source on stdin."""

import sys


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one baseline occurrence of {old!r}")
    return text.replace(old, new)


table = """// Slot zero denotes an untouched port. Only seeds, division outputs and
// visited ports need rows. Marks and the component order still use graph IDs.
struct Entries {
    slots: Vec<usize>,
    rows: Vec<Entry>,
}

impl Entries {
    const EMPTY: Entry = Entry {
        mark: Id::MAX,
        evidence: Evidence {
            lower: Bound::NEVER,
            live: false,
            structured: false,
        },
    };

    fn new(n: usize) -> Self {
        Self {
            slots: vec![0; n],
            rows: Vec::with_capacity(n.min(8)),
        }
    }

    fn len(&self) -> usize {
        self.slots.len()
    }

    #[cfg(test)]
    fn iter(&self) -> impl Iterator<Item = &Entry> {
        (0..self.len()).map(|i| &self[i])
    }
}

impl std::ops::Index<Id> for Entries {
    type Output = Entry;

    #[inline]
    fn index(&self, i: Id) -> &Entry {
        match self.slots[i] {
            0 => &Self::EMPTY,
            k => &self.rows[k - 1],
        }
    }
}

impl std::ops::IndexMut<Id> for Entries {
    #[inline]
    fn index_mut(&mut self, i: Id) -> &mut Entry {
        let slot = &mut self.slots[i];
        if *slot == 0 {
            self.rows.push(Self::EMPTY);
            *slot = self.rows.len();
        }
        &mut self.rows[*slot - 1]
    }
}

"""

dense = """            entries: vec![
                Entry {
                    mark: Id::MAX,
                    evidence: Evidence::default()
                };
                g.ports.len()
            ],"""

reached = """    pub(super) fn reached(&self, i: Id) -> Option<Id> {
        let mark = self.entries[i].mark;
        (mark < self.entries.len()).then_some(mark)
    }

"""

source = sys.stdin.read()
head = "pub(super) struct Inputs {\n    entries: "
source = replace_once(source, head + "Vec<Entry>,", table + head + "Entries,")
source = replace_once(source, dense, "            entries: Entries::new(g.ports.len()),")
getter = "    pub fn get(&self, i: Id) -> Evidence {"
source = replace_once(source, getter, reached + getter)
sys.stdout.write(source)
