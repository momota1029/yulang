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
struct Entry {
    // [0,n) is a completed representative, [n,2n) is an active slot.
    // Unvisited entries hold MAX or 2n + the last division supplier.
    // The frame takes that edge on entry, before overwriting the mark.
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

struct Frame<'a> {
    slot: usize,
    low: usize,
    before: &'a [Id],
    division: Id,
    total: Evidence,
}

// The virtual edge follows every ordinary predecessor. Remember its
// kind across descent until the completed child has been transferred.
const SENT: Id = Id::MAX - 1;

impl Frame<'_> {
    fn next(&mut self) -> Option<Id> {
        if let Some((&first, rest)) = self.before.split_first() {
            self.before = rest;
            Some(first)
        } else if self.division < SENT {
            Some(std::mem::replace(&mut self.division, SENT))
        } else {
            None
        }
    }
}

impl Inputs {
    pub fn new(g: &mut Graph) -> Self {
        let mut inputs = Self::empty(g);
        // The last temporary edge at an associated output determines
        // its conditional transfer. Preserve earlier edges at a shared
        // output in their insertion order, just as appending all and
        // removing the last edge per output would do.
        for &(carrier, out, op) in &g.operators {
            if op == Arithmetic::Div
                && let Some(previous) = inputs.set_division(out, carrier)
            {
                g.before.push(out, previous);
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

    fn set_division(&mut self, out: Id, carrier: Id) -> Option<Id> {
        let base = 2 * self.entries.len();
        let old = std::mem::replace(&mut self.entries[out].mark, base + carrier);
        (old != Id::MAX).then(|| old - base)
    }

    fn empty(g: &Graph) -> Self {
        const { assert!(size_of::<Port>() >= 3) }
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
        let n = self.entries.len();
        let mut active = SmallVec::<[Id; 8]>::new();
        let mut stack = SmallVec::<[Frame; 4]>::new();
        let enter = |inputs: &mut Self, active: &mut SmallVec<[Id; 8]>, i: Id| {
            let entry = &mut inputs.entries[i];
            let before = &g.before[i];
            let division = if entry.mark == Id::MAX {
                Id::MAX
            } else {
                entry.mark - 2 * n
            };
            let mut total = entry.evidence;
            total.lower = g.ports[i].lower;
            // A terminal supplier is a singleton component. Publish it
            // in the same order without pushing either stack.
            if before.is_empty() && division == Id::MAX {
                entry.mark = i;
                entry.evidence = total;
                inputs.open |= total.live;
                if keep_order {
                    inputs.order.push(i);
                }
                return None;
            }
            let slot = active.len();
            entry.mark = n + slot;
            active.push(i);
            Some(Frame {
                slot,
                low: slot,
                before,
                division,
                total,
            })
        };
        // Iterative Tarjan. A suffix can be retired as soon as its
        // first vertex finishes without reaching an earlier active one.
        for root in roots {
            if self.entries[root].mark < 2 * n {
                continue;
            }
            let Some(frame) = enter(self, &mut active, root) else {
                continue;
            };
            stack.push(frame);
            while let Some(frame) = stack.last_mut() {
                let completed = if let Some(j) = frame.next() {
                    #[cfg(test)]
                    {
                        self.visits += 1;
                    }
                    let mark = self.entries[j].mark;
                    if mark < n {
                        self.entries[mark].evidence
                    } else if mark < 2 * n {
                        frame.low = frame.low.min(mark - n);
                        continue;
                    } else {
                        if let Some(child) = enter(self, &mut active, j) {
                            stack.push(child);
                            continue;
                        }
                        self.entries[j].evidence
                    }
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
                    let i = active[done.slot];
                    self.open |= done.total.live;
                    self.entries[i].evidence = done.total;
                    let members = &active[done.slot..];
                    for &j in members {
                        self.entries[j].mark = i;
                    }
                    if keep_order {
                        self.order.extend_from_slice(members);
                    }
                    active.truncate(done.slot);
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
                    .transfer(completed, &g.ports[dst], parent.division == SENT);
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
