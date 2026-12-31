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
        } else if port.annotated {
            self.lower = self.lower.join(from.lower);
        } else {
            self.include(from);
        }
    }
}

#[derive(Clone, Copy)]
struct Entry {
    // MAX is unvisited, [0,n) is a completed representative, and
    // [n,2n) is the offset of the vertex on the active stack plus n.
    mark: Id,
    evidence: Evidence,
}

pub(super) struct Inputs {
    entries: Vec<Entry>,
    // Drained components, suppliers first. Only needed when more
    // than one dictionary could survive selection.
    order: Vec<Id>,
    pub open: bool,
    #[cfg(test)]
    visits: usize,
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
        let mut division = Vec::new();
        for &(carrier, out, op) in &g.operators {
            if op == Arithmetic::Div {
                if division.is_empty() {
                    division.resize(g.ports.len(), Id::MAX);
                }
                let previous = std::mem::replace(&mut division[out], carrier);
                if previous != Id::MAX {
                    g.ports[out].before.push(previous);
                }
            }
        }
        inputs.seeds(g);
        let roots = g
            .operators
            .iter()
            .flat_map(|&(a, b, _)| [a, b])
            .chain(g.comparisons.iter().flat_map(|&(a, b, _)| [a, b]));
        inputs.collect(g, roots, &division, g.operators.len() > 1);
        inputs
    }

    fn empty(g: &Graph) -> Self {
        const { assert!(size_of::<Port>() >= 2) }
        Self {
            entries: vec![
                Entry {
                    mark: Id::MAX,
                    evidence: Evidence::default()
                };
                g.ports.len()
            ],
            order: Vec::new(),
            open: false,
            #[cfg(test)]
            visits: 0,
        }
    }

    fn seeds(&mut self, g: &mut Graph) {
        // Only the written structure can expose an input. Do not
        // follow value predecessors through a projected product.
        let mut hidden = g.rows.empty_buffer();
        if !g.product_bounds.is_empty() {
            hidden.extend(g.ports.iter_mut().map(|p| std::mem::take(&mut p.before)));
        }
        let shared: PortSet = shared::Ports::new(g).leaves.into_iter().collect();
        g.mark_interface(g.members.iter().chain(&g.projections).copied(), |i, pos| {
            if !pos
                && !g.ports[i].annotated
                && g.ports[i].closed_number.is_none()
                && !shared.contains(&i)
            {
                // Even a seed outside the traversed slice starts
                // graph-wide propagation of the upper bounds.
                self.open = true;
                self.entries[i].evidence.live = true;
            }
        });
        for (port, before) in g.ports.iter_mut().zip(hidden.drain(..)) {
            port.before = before;
        }
        for &(_, _, item) in &g.elements {
            self.open = true;
            self.entries[item].evidence.live = true;
        }
        for &target in g.product_bounds.keys() {
            self.entries[target].evidence.structured = true;
        }
    }

    fn collect(
        &mut self,
        g: &Graph,
        roots: impl Iterator<Item = Id>,
        division: &[Id],
        keep_order: bool,
    ) {
        let n = self.entries.len();
        let mut active = SmallVec::<[Id; 8]>::new();
        let mut stack = SmallVec::<[Frame; 4]>::new();
        let enter = |entries: &mut [Entry], active: &mut SmallVec<[Id; 8]>, i: Id| {
            let slot = active.len();
            entries[i].mark = n + slot;
            active.push(i);
            let mut total = entries[i].evidence;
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
                let before = &g.ports[i].before;
                let child = before.get(frame.next).copied().or_else(|| {
                    (frame.next == before.len())
                        .then(|| division.get(i).copied())
                        .flatten()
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
                let dst = &g.ports[active[parent.slot]];
                parent
                    .total
                    .transfer(completed, dst, parent.next > dst.before.len());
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
            if !self.entries[root].evidence.live
                && g.ports[i].before.iter().any(|&k| self.get(k).live)
            {
                self.entries[root].evidence.live = true;
            }
        }
    }
}

#[cfg(test)]
mod tests;
