//! OperatorSharing.Valid.shared and resume_kept. One owner per live
//! (role, port) and one class per input, across all growth of the graph.
use super::*;

type Request = (Id, Id, Arithmetic);
const ROLES: usize = 5;
const NONE: usize = usize::MAX;

fn role(op: Arithmetic) -> usize {
    match op {
        Arithmetic::Add => 0,
        Arithmetic::Sub => 1,
        Arithmetic::Mul => 2,
        Arithmetic::Div => 3,
        Arithmetic::Eq => 4,
    }
}

pub(super) fn repeated(requests: &[Request]) -> bool {
    let mut seen = 0u8;
    requests.iter().any(|&(_, _, op)| {
        let bit = 1 << role(op);
        let repeated = seen & bit != 0;
        seen |= bit;
        repeated
    })
}

struct Class {
    parent: usize,
    size: usize,
    // Group order depends on the first surviving site, not on tree rank.
    first: usize,
}

struct Sharing {
    owners: PortMap<[usize; ROLES]>,
    classes: Vec<Class>,
    pending: Vec<(usize, Id)>,
    removed: Vec<(usize, usize)>,
    #[cfg(test)]
    visits: usize,
}

impl Sharing {
    fn seed(g: &Graph) -> Option<Self> {
        let mut this = Self {
            owners: PortMap::default(),
            classes: Vec::with_capacity(g.operators.len()),
            pending: Vec::new(),
            removed: Vec::new(),
            #[cfg(test)]
            visits: 0,
        };
        // Install every seed before exploring suppliers. Only a direct
        // cross-role alias prevents a unique surviving carrier.
        for (i, &(c, _, op)) in g.operators.iter().enumerate() {
            this.classes.push(Class {
                parent: i,
                size: 1,
                first: i,
            });
            let slots = this.owners.entry(c).or_insert([NONE; ROLES]);
            let k = role(op);
            let first = slots[k];
            if first != NONE {
                this.unite(first, i);
            } else if slots.iter().any(|&j| j != NONE) {
                return None;
            } else {
                slots[k] = i;
                this.pending.extend(g.before[c].iter().map(|&v| (i, v)));
            }
        }
        Some(this)
    }

    fn root(&mut self, mut i: usize) -> usize {
        while self.classes[i].parent != i {
            let parent = self.classes[i].parent;
            self.classes[i].parent = self.classes[parent].parent;
            i = self.classes[i].parent;
        }
        i
    }

    fn unite(&mut self, i: usize, j: usize) {
        let (mut a, mut b) = (self.root(i), self.root(j));
        if a == b {
            return;
        }
        if self.classes[a].size < self.classes[b].size {
            std::mem::swap(&mut a, &mut b);
        }
        let x = self.classes[a].first;
        let y = self.classes[b].first;
        self.classes[b].parent = a;
        self.classes[a].size += self.classes[b].size;
        self.classes[a].first = x.min(y);
        self.removed.push((a, x.max(y)));
    }

    fn walk(&mut self, g: &Graph, live: &impl Fn(Id) -> bool) {
        while let Some((origin, v)) = self.pending.pop() {
            #[cfg(test)]
            {
                self.visits += 1;
            }
            if !live(v) {
                continue;
            }
            let k = role(g.operators[origin].2);
            let owner = &mut self.owners.entry(v).or_insert([NONE; ROLES])[k];
            if *owner == NONE {
                *owner = origin;
                self.pending
                    .extend(g.before[v].iter().map(|&w| (origin, w)));
            } else if *owner != origin {
                let other = *owner;
                self.unite(origin, other);
            }
        }
    }

    // Only owners present before the new wave need a notification. An
    // owner installed later will traverse the enlarged row in full.
    fn added(&mut self, from: Id, to: Id) {
        if let Some(row) = self.owners.get(&from) {
            for &owner in row {
                if owner != NONE {
                    self.pending.push((owner, to));
                }
            }
        }
    }

    fn run(
        &mut self,
        g: &mut Graph,
        live: &impl Fn(Id) -> bool,
        upper: &mut UpperDelta,
        writes: &mut impl Writes,
    ) {
        let mut remaining = g.operators.len();
        while remaining > 1 {
            self.walk(g, live);
            if self.removed.is_empty() {
                break;
            }
            // Resolve all leaders before making any new edges visible.
            let first_wave = remaining == g.operators.len();
            remaining -= self.removed.len();
            for i in 0..self.removed.len() {
                let root = self.root(self.removed[i].0);
                self.removed[i].0 = self.classes[root].first;
            }
            // Deliver exactly the old group-major, then site-major order.
            self.removed.sort_unstable();
            for i in 0..self.removed.len() {
                let (first, removed) = self.removed[i];
                let keep @ (a, b, op) = g.operators[first];
                let drop @ (x, y, _) = g.operators[removed];
                merge(g, upper, keep, drop, writes);
                self.added(a, x);
                self.added(x, a);
                if op == Arithmetic::Div {
                    self.added(b, y);
                    self.added(y, b);
                }
            }
            self.removed.clear();
            // The old loop calls request on every survivor. Only the
            // first wave can change division flags, even for a site
            // whose demand disappears during a subsequent wave.
            if first_wave {
                for (i, &(_, out, op)) in g.operators.iter().enumerate() {
                    if op == Arithmetic::Div {
                        let root = self.root(i);
                        if self.classes[root].first == i {
                            if !g.ports[out].dividing() {
                                writes.output(g, out);
                                g.ports[out].set_dividing(true);
                            }
                        }
                    }
                }
            }
        }
        if remaining != g.operators.len() {
            let mut i = 0;
            g.operators.retain(|_| {
                let root = self.root(i);
                let keep = self.classes[root].first == i;
                i += 1;
                keep
            });
            debug_assert_eq!(g.operators.len(), remaining);
        }
    }
}

// No graph changes before the alias check has succeeded.
pub(super) fn group(
    g: &mut Graph,
    live: &impl Fn(Id) -> bool,
    upper: &mut UpperDelta,
    writes: &mut impl Writes,
) -> bool {
    let Some(mut state) = Sharing::seed(g) else {
        return false;
    };
    state.run(g, live, upper, writes);
    true
}

pub(super) fn merge(
    g: &mut Graph,
    upper: &mut UpperDelta,
    (a, b, op): Request,
    (x, y, other): Request,
    writes: &mut impl Writes,
) {
    debug_assert_eq!(op, other);
    let locations = g.operator_sites.edit();
    if let Some(sites) = locations.remove(&x) {
        locations.entry(a).or_default().extend(sites);
    }
    writes.output(g, a);
    g.before.push(a, x);
    writes.output(g, x);
    g.before.push(x, a);
    upper.changed(g, a);
    upper.changed(g, x);
    if op == Arithmetic::Div {
        writes.output(g, b);
        g.before.push(b, y);
        writes.output(g, y);
        g.before.push(y, b);
        upper.changed(g, b);
        upper.changed(g, y);
    }
}

#[cfg(test)]
mod tests;
