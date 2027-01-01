//! OperatorFold.stream_exact and agree. Read the borrowed predecessor
//! lists from both endpoints of every request. A completed component
//! exposes one answer. Only whole answers cross annotation and division
//! boundaries, neither transfer is used on an edge within that component.
use super::*;
use smallvec::SmallVec;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(super) struct Evidence {
    pub lower: Bound,
    pub live: bool,
    pub structured: bool,
}

impl Evidence {
    fn include(&mut self, rhs: Self) {
        self.lower = self.lower.join(rhs.lower);
        self.live |= rhs.live;
        self.structured |= rhs.structured;
    }

    fn transfer(&mut self, from: Self, port: &Port, division: bool) {
        if division {
            if !from.live
                && !from.structured
                && from.lower != Bound::NEVER
                && from.lower.meet(Bound::scalar(Base::Float)) == from.lower
            {
                self.lower = self.lower.join(from.lower).join(Bound::scalar(Base::Rat));
            } else {
                self.live = true;
            }
        } else if port.annotated() {
            self.lower = self.lower.join(from.lower);
        } else {
            self.include(from);
        }
    }
}

#[derive(Clone, Copy)]
pub(in super::super) struct Entry {
    port: Id,
    division: Id,
    // MAX is unvisited, [0,n) is a completed representative, and
    // [n,2n) is the offset of the vertex on the active stack plus n.
    mark: Id,
    evidence: Evidence,
}

const EMPTY: Entry = Entry {
    port: Id::MAX,
    mark: Id::MAX,
    division: Id::MAX,
    evidence: Evidence {
        lower: Bound::NEVER,
        live: false,
        structured: false,
    },
};

// OperatorFold.Scratch.reset / update. Positions outlive the answers.
// An old position may already have been occupied by a different port.
#[derive(Default)]
pub(in super::super) struct Entries {
    index: Vec<usize>,
    rows: Vec<Entry>,
}

pub(in super::super) type Spare = Rc<std::cell::Cell<Entries>>;

impl Entries {
    #[inline]
    fn position(&self, i: Id) -> Option<usize> {
        let &slot = self.index.get(i)?;
        (self.rows.get(slot)?.port == i).then_some(slot)
    }
}

impl std::ops::Index<Id> for Entries {
    type Output = Entry;

    #[inline]
    fn index(&self, i: Id) -> &Entry {
        match self.position(i) {
            Some(j) => &self.rows[j],
            None => &EMPTY,
        }
    }
}

impl std::ops::IndexMut<Id> for Entries {
    #[inline]
    fn index_mut(&mut self, i: Id) -> &mut Entry {
        if let Some(j) = self.position(i) {
            return &mut self.rows[j];
        }
        if i >= self.index.len() {
            self.index.resize(i + 1, 0);
        }
        self.index[i] = self.rows.len();
        self.rows.push(Entry { port: i, ..EMPTY });
        self.rows.last_mut().unwrap()
    }
}

pub(super) struct Inputs {
    entries: Entries,
    spare: Option<Spare>,
    // Drained components, suppliers first. Only needed when more
    // than one dictionary could survive selection.
    order: Vec<Id>,
    pub open: bool,
    #[cfg(test)]
    visits: usize,
}

// A simultaneous probe takes its own storage. No answer survives
// this solve, even when a comparison or an operator fails early.
impl Drop for Inputs {
    fn drop(&mut self) {
        if let Some(spare) = &self.spare {
            self.entries.rows.clear();
            spare.set(std::mem::take(&mut self.entries));
        }
    }
}

struct Frame {
    slot: usize,
    low: usize,
    next: usize,
    total: Evidence,
}

impl Inputs {
    pub fn new(g: &mut Graph) -> Self {
        let mut inputs = Self::empty(g);
        // The last temporary edge at an associated output determines
        // its conditional transfer. Preserve earlier edges at a shared
        // output in their insertion order, just as appending all and
        // removing the last edge per output would do.
        for &(carrier, out, op) in &g.operators {
            if op == Arithmetic::Div {
                let previous = std::mem::replace(&mut inputs.entries[out].division, carrier);
                if previous != Id::MAX {
                    g.before.push(out, previous);
                }
            }
        }
        inputs.seeds(g);
        let roots = g
            .operators
            .iter()
            .flat_map(|&(a, b, _)| [a, b])
            .chain(g.comparisons.iter().flat_map(|&(a, b, _)| [a, b]));
        inputs.collect(g, roots, g.operators.len() > 1);
        inputs
    }

    fn empty(g: &Graph) -> Self {
        const { assert!(size_of::<Port>() >= 2) }
        Self {
            entries: g
                .operator_spare
                .as_ref()
                .map_or_else(Entries::default, |s| s.take()),
            spare: g.operator_spare.clone(),
            order: Vec::new(),
            open: false,
            #[cfg(test)]
            visits: 0,
        }
    }

    fn seeds(&mut self, g: &mut Graph) {
        // Only the written structure can expose an input. Do not
        // follow value predecessors through a projected product.
        let hidden = (!g.product_bounds.is_empty()).then(|| std::mem::take(&mut g.before));
        let shared: PortSet = shared::Ports::leaves(g).collect();
        g.mark_interface(g.members.iter().chain(&g.projections).copied(), |i, pos| {
            if !pos
                && !g.ports[i].annotated()
                && g.ports[i].closed_number.is_none()
                && !shared.contains(&i)
            {
                // Even a seed outside the traversed slice starts
                // graph-wide propagation of the upper bounds.
                self.open = true;
                self.entries[i].evidence.live = true;
            }
        });
        if let Some(before) = hidden {
            g.before = before;
        }
        for &(_, _, item) in &g.elements {
            self.open = true;
            self.entries[item].evidence.live = true;
        }
        for &target in g.product_bounds.keys() {
            self.entries[target].evidence.structured = true;
        }
    }

    fn collect(&mut self, g: &Graph, roots: impl Iterator<Item = Id>, keep_order: bool) {
        let n = g.ports.len();
        let mut active = SmallVec::<[Id; 8]>::new();
        let mut stack = SmallVec::<[Frame; 4]>::new();
        let enter = |entries: &mut Entries, active: &mut SmallVec<[Id; 8]>, i: Id| {
            let slot = active.len();
            let entry = &mut entries[i];
            entry.mark = n + slot;
            active.push(i);
            let mut total = entry.evidence;
            total.lower = g.ports[i].lower;
            Frame {
                slot,
                low: slot,
                next: 0,
                total,
            }
        };
        // Iterative Tarjan. A suffix can be retired as soon as its
        // first vertex finishes without reaching an earlier active one.
        for root in roots {
            if self.entries[root].mark != Id::MAX {
                continue;
            }
            stack.push(enter(&mut self.entries, &mut active, root));
            while let Some(frame) = stack.last_mut() {
                let i = active[frame.slot];
                let before = &g.before[i];
                let child = before.get(frame.next).copied().or_else(|| {
                    (frame.next == before.len())
                        .then(|| self.entries[i].division)
                        .filter(|&x| x != Id::MAX)
                });
                let completed = if let Some(j) = child {
                    frame.next += 1;
                    #[cfg(test)]
                    {
                        self.visits += 1;
                    }
                    let mark = self.entries[j].mark;
                    if mark == Id::MAX {
                        stack.push(enter(&mut self.entries, &mut active, j));
                        continue;
                    }
                    if mark >= n {
                        frame.low = frame.low.min(mark - n);
                        continue;
                    }
                    self.entries[mark].evidence
                } else {
                    let done = stack.pop().unwrap();
                    if done.low < done.slot {
                        // Part of the parent's component. This subtree
                        // contributes directly, even under an annotation.
                        let parent = stack.last_mut().unwrap();
                        parent.low = parent.low.min(done.low);
                        parent.total.include(done.total);
                        continue;
                    }
                    self.open |= done.total.live;
                    self.entries[i].evidence = done.total;
                    for j in active.drain(done.slot..) {
                        self.entries[j].mark = i;
                        if keep_order {
                            self.order.push(j);
                        }
                    }
                    if stack.is_empty() {
                        break;
                    }
                    done.total
                };
                // The same transfer applies to an earlier component
                // and to a child which has just closed.
                let parent = stack.last_mut().unwrap();
                let dst = active[parent.slot];
                parent
                    .total
                    .transfer(completed, &g.ports[dst], parent.next > g.before[dst].len());
            }
        }
    }

    pub fn get(&self, i: Id) -> Evidence {
        self.entries[self.entries[i].mark].evidence
    }

    // Unresolved division outputs are seeds themselves. Resolved
    // divisions now have genuine edges to the corresponding carriers.
    // Use the original components, in supplier-first order.
    pub fn group(&mut self, g: &Graph) {
        for &(carrier, out, _) in &g.operators {
            for i in [carrier, out] {
                let root = self.entries[i].mark;
                self.entries[root].evidence.live = true;
            }
        }
        for &i in &self.order {
            let root = self.entries[i].mark;
            if !self.entries[root].evidence.live && g.before[i].iter().any(|&k| self.get(k).live) {
                self.entries[root].evidence.live = true;
            }
        }
    }
}

#[cfg(test)]
mod tests;
