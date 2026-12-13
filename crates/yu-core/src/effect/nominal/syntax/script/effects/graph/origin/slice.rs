//! Fresh.ScriptSlice.local_cut and reuse. Resolve a DAG of row queries
//! in postorder without recursion or enumerating expanded send paths.
use super::*;

pub(super) struct Frame {
    kept: Vec<Route>,
    pending: Vec<Branch>,
    dispatch: Option<Dispatch>,
}

// A resumption may still enter an arm from *inside* the selected
// instruction. Its destination is known only after cutting the child.
struct Dispatch {
    graph: Rc<Graph>,
    original: Vec<Route>,
    targets: Vec<usize>,
}

// Identity is scoped to one traversal. Its borrowed input occurrences
// keep every original row alive until the table is dropped.
#[derive(Eq, Hash, PartialEq)]
struct Key {
    row: *const Row,
    selected: Vec<usize>,
}

struct Branch {
    input: Rc<Row>,
    key: Key,
    links: Vec<Route>,
}

impl Frame {
    // Keep a whole child if a strictly earlier source can reach its
    // call site. Only simultaneous source and destination sites need
    // to inspect the order in the child.
    pub(super) fn new(
        op: usize,
        routes: impl Iterator<Item = Route>,
        selected: impl Fn(usize) -> bool,
        active: impl Fn(usize) -> bool,
        live: impl Fn(usize) -> bool,
        graph: Option<&Rc<Graph>>,
    ) -> Self {
        let mut dispatch = graph.filter(|g| !g.gates.is_empty()).map(|g| Dispatch {
            graph: g.clone(),
            original: Vec::new(),
            targets: Vec::new(),
        });
        let mut kept = Vec::new();
        let mut pending = Vec::new();
        let mut groups = HashMap::new();
        for r in routes {
            if let Some(d) = &mut dispatch {
                d.original.push(r.clone());
            }
            if live(r.pc) {
                kept.push(r);
            } else if active(r.pc) {
                if let Some(child) = &r.inner {
                    let index = *groups.entry(r.pc).or_insert_with(|| {
                        pending.push(Branch {
                            input: child.row.clone(),
                            key: Key {
                                row: Rc::as_ptr(&child.row),
                                selected: Vec::new(),
                            },
                            links: Vec::new(),
                        });
                        pending.len() - 1
                    });
                    let branch = &mut pending[index];
                    debug_assert!(Rc::ptr_eq(&child.row, &branch.input));
                    if selected(r.slot) {
                        branch.key.selected.push(child.slot);
                    }
                    branch.links.push(r);
                } else if r.prior.has(op) {
                    kept.push(r);
                }
            }
        }
        pending.retain_mut(|b| {
            b.key.selected.sort_unstable();
            b.key.selected.dedup();
            !b.key.selected.is_empty()
        });
        Self {
            kept,
            pending,
            dispatch,
        }
    }

    pub(super) fn resolve(self, op: usize) -> Vec<Route> {
        if self.pending.is_empty() {
            return self.kept;
        }
        let mut stack = vec![self];
        let mut cache = HashMap::<Key, Cut>::new();
        loop {
            let frame = stack.last_mut().unwrap();
            if let Some(job) = frame.pending.last() {
                if let Some(cut) = cache.get(&job.key) {
                    frame.pending.pop().unwrap().apply(cut, frame);
                } else {
                    let next = job.start(op);
                    stack.push(next);
                }
                continue;
            }
            let out = stack.pop().unwrap().finish();
            let Some(parent) = stack.last_mut() else {
                return out;
            };
            let job = parent.pending.pop().unwrap();
            let cut = Cut::new(job.input.region.clone(), job.input.width, out);
            let key = job.apply(&cut, parent);
            cache.insert(key, cut);
        }
    }

    fn finish(mut self) -> Vec<Route> {
        if let Some(d) = self.dispatch
            && !d.targets.is_empty()
        {
            // ScriptTransfer.restore. Entering the instruction anew
            // restores its original routes, even if a local cut lost them.
            let live = d.graph.reach(d.targets);
            let reached = |r: &Route| live[r.pc - d.graph.owner];
            self.kept.retain(|r| !reached(r));
            self.kept.extend(d.original.into_iter().filter(reached));
        }
        self.kept
    }
}

impl Branch {
    fn start(&self, op: usize) -> Frame {
        let mut selected = vec![false; self.input.width];
        for &i in &self.key.selected {
            selected[i] = true;
        }
        let starts: HashSet<_> = self
            .input
            .routes
            .iter()
            .filter(|r| selected[r.slot])
            .map(|r| r.pc)
            .collect();
        let graph = &self.input.region;
        let live = graph.successors(starts.iter().copied());
        Frame::new(
            op,
            self.input.routes.iter().cloned(),
            |i| selected[i],
            |pc| starts.contains(&pc),
            |pc| live[pc - graph.owner],
            Some(graph),
        )
    }

    fn apply(self, cut: &Cut, parent: &mut Frame) -> Key {
        if let Some(d) = &mut parent.dispatch
            && let Some(gates) = d.graph.gates.get(&self.links[0].pc)
        {
            for &(slot, arm) in gates {
                if cut.kept[slot] {
                    d.targets.push(arm);
                }
            }
        }
        for mut route in self.links {
            let child = route.inner.as_mut().unwrap();
            if cut.kept[child.slot] {
                child.row = cut.row.clone();
                parent.kept.push(route);
            }
        }
        self.key
    }
}
