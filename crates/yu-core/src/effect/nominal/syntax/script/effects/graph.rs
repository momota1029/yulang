//! Control-flow overapproximation for resumptions. A nested wrapped
//! call can run the action suffix, value arms and operation arms again.
//! Keep return addresses separate from the normal fall-through edge.
use super::*;
mod edges;
use edges::Edges;
mod origin;
pub(super) use origin::Origin;
mod reinstall;
pub(super) use reinstall::{Reinstall, Suffix};
mod order;
mod suspension;
pub(super) use order::Before;
use rustc_hash::FxHashMap;
use std::collections::HashSet;

#[derive(Default)]
pub(super) struct Routes {
    // Both tables use (instruction address, operation).
    pub wraps: Vec<(usize, usize)>,
    intercepted: Vec<Intercept>,
    // Original PCs whose only execution is through a continuation.
    suspended: Vec<usize>,
    // Original sites stay conservative until the suffix of every
    // reachable first interception has been published at a use of k.
    pending: HashSet<usize>,
}

struct Intercept {
    pc: usize,
    op: usize,
    // The arm can be entered on reaching this instruction, but is
    // not necessarily reachable *after* an escaping send at the site.
    entry_only: bool,
    slot: Option<usize>,
    packed: bool,
}

impl Routes {
    pub(super) fn publish(&mut self, operation: usize) {
        self.pending.remove(&operation);
    }

    pub(super) fn transferred(&self) -> &[usize] {
        if self.pending.is_empty() {
            &self.suspended
        } else {
            &[]
        }
    }

    pub fn capture(
        &mut self,
        owner: usize,
        action: &[Occurrence],
        clauses: &[Clause],
        covered: &HashSet<usize>,
    ) {
        self.intercepted.clear();
        let ops: HashSet<_> = clauses.iter().map(|c| c.operation).collect();
        let hit = |q: &Occurrence| ops.contains(&q.operation) && !q.hidden.contains(&owner);
        let escapes = |q: &Occurrence| !covered.contains(&q.operation) || q.hidden.contains(&owner);
        // The action is sorted by PC. Test only sites where an
        // escaping event and a possible interception coexist.
        for site in action.chunk_by(|a, b| a.pc == b.pc) {
            if !site.iter().any(hit) {
                continue;
            }
            let packed = site.len() > 1
                || site[0].origin.is_some()
                || !matches!(site[0].before, Before::Empty);
            let mixed = site.iter().any(escapes);
            for q in site {
                if hit(q) {
                    // A summarized recursive leaf has no interior
                    // coordinate. Keep its possible transfers.
                    let slot = q.origin.as_ref().map(|origin| origin.slot);
                    self.intercepted.push(Intercept {
                        pc: q.pc,
                        op: q.operation,
                        entry_only: mixed && (slot.is_some() || matches!(q.before, Before::Empty)),
                        slot,
                        packed,
                    });
                }
            }
        }
    }
}

// With SmallVec's union storage both arms of an Unless fit in the
// same space as one successor. Larger switches spill in written order.
type Successors = smallvec::SmallVec<[usize; 2]>;

pub(super) struct Graph {
    owner: usize,
    end: usize,
    edges: Edges,
    // A slice at this PC can reach the arm iff the child row still
    // contains the triggering slot. Fresh entrants use ordinary edges.
    gates: HashMap<usize, Vec<(usize, usize)>>,
    suspended: HashSet<usize>,
}

impl Graph {
    // Each vertex stands for one already published suffix. Keep the
    // alternatives at separate PCs so cuts can still see their order.
    pub(super) fn publish_suffixes(edges: Vec<Vec<usize>>, sends: &mut Vec<Occurrence>) {
        let g = Self {
            owner: 0,
            end: edges.len(),
            edges: Edges::rows(edges.into_iter().map(Successors::from_vec).collect()),
            gates: HashMap::new(),
            suspended: HashSet::new(),
        };
        Origin::publish(Rc::new(g), sends);
    }

    fn reach(&self, mut todo: Vec<usize>) -> Vec<bool> {
        let mut live = vec![false; self.edges.len()];
        self.walk(&mut live, &mut todo, None);
        live
    }

    fn walk(&self, live: &mut [bool], todo: &mut Vec<usize>, stop: Option<usize>) -> bool {
        while let Some(mut i) = todo.pop() {
            while !std::mem::replace(&mut live[i], true) {
                if Some(i) == stop {
                    return true;
                }
                // Follow the last successor directly, in the same LIFO
                // order as pushing the whole row then popping it.
                let Some((&next, rest)) = self.edges[i].split_last() else {
                    break;
                };
                if !rest.is_empty() {
                    todo.extend_from_slice(rest);
                }
                i = next;
            }
        }
        false
    }

    pub(super) fn build(owner: usize, steps: &[Step], routes: &HashMap<usize, Routes>) -> Self {
        let mut g = Self {
            owner,
            end: steps.len(),
            edges: Edges::new(steps.len() - owner),
            gates: HashMap::new(),
            suspended: HashSet::new(),
        };
        // Only compiler-assigned PCs and operation indices are keys here.
        let mut returns = FxHashMap::default();
        let mut entries = FxHashMap::default();
        for (pc, step) in steps.iter().enumerate().skip(owner + 1) {
            match step {
                Step::Defer(body) => {
                    g.edge(pc, body.end);
                    continue;
                }
                Step::Jump(dst) => {
                    g.edge(pc, *dst);
                    continue;
                }
                Step::Switch { targets, .. } => {
                    for &dst in targets {
                        g.edge(pc, dst);
                    }
                    continue;
                }
                Step::Unless { target, .. } => g.edge(pc, *target),
                // A junction retries strictly after the offer.
                Step::Offer { end, .. } if *end < steps.len() => {
                    g.edge(*end, pc + 1);
                }
                Step::Handler(op) => match op.as_ref() {
                    Control::Closing(crate::recursive::branch::handlers::Closing::Route {
                        target,
                        ..
                    }) => g.edge(pc, *target),
                    Control::Procedure(h) => {
                        g.edge(pc, h.after);
                        continue;
                    }
                    Control::Enter(h) => {
                        if let Some(nested) = routes.get(&pc) {
                            g.suspended.extend(&nested.suspended);
                            returns.insert(pc, g.link(nested, h, &mut entries, steps));
                        }
                    }
                    // A value arm returning to the delimiter outside
                    // this region cannot fall through to another arm.
                    Control::Finish { owner: id, .. } if *id < owner => continue,
                    Control::Finish { owner: id, .. } => {
                        if let Some(&ret) = returns.get(id) {
                            g.edges.push(pc - owner, ret);
                            continue;
                        }
                        // A transparent function boundary has just
                        // one normal exit, with no handler routes.
                    }
                    _ => (),
                },
                _ => (),
            }
            g.edge(pc, successor(pc, step));
        }
        // A path from another instruction reaches the entrance.
        // A strict suffix starting at this PC starts past that entrance.
        if !entries.is_empty() {
            g.edges.redirect(&entries);
            for (pc, entry) in entries {
                g.edges.push(entry, pc);
            }
        }
        g
    }

    fn edge(&mut self, from: usize, to: usize) {
        if self.owner < to && to < self.end {
            self.edges.push(from - self.owner, to - self.owner);
        }
    }

    // Factor fan-out through one vertex per (owner, operation, direction),
    // and one common return vertex. Avoid a product of sites and arms.
    fn link(
        &mut self,
        routes: &Routes,
        h: &Code,
        entries: &mut FxHashMap<usize, usize>,
        steps: &[Step],
    ) -> usize {
        let mut hubs = FxHashMap::default();
        for arm in &h.clauses {
            let (handle, _) = *hubs
                .entry(arm.operation)
                .or_insert_with(|| (self.edges.vertex(), self.edges.vertex()));
            self.edges.push(handle, arm.entry - self.owner);
        }
        for site in &routes.intercepted {
            let (handle, resume) = hubs[&site.op];
            let pc = site.pc - self.owner;
            let from = if site.entry_only {
                if let Some(slot) = site.slot {
                    self.gates.entry(site.pc).or_default().push((slot, handle));
                }
                *entries.entry(pc).or_insert_with(|| self.edges.vertex())
            } else {
                pc
            };
            self.edges.push(from, handle);
            // A wrapped call may continue *inside* the procedure.
            self.edges.push(
                resume,
                if site.packed {
                    pc
                } else {
                    successor(site.pc, &steps[site.pc]) - self.owner
                },
            );
        }
        let ret = self.edges.vertex();
        if h.after < self.end {
            self.edges.push(ret, h.after - self.owner);
        }
        for &(call, op) in &routes.wraps {
            let (_, resume) = hubs[&op];
            self.edges.push(call - self.owner, resume);
            self.edges
                .push(ret, successor(call, &steps[call]) - self.owner);
        }
        ret
    }
}

// Keep the last traversal local to this series of queries. Published
// origins share the immutable graph, never the scratch state.
pub(super) struct Residuals {
    graph: Rc<Graph>,
    root: Option<usize>,
    live: Vec<bool>,
}

impl Residuals {
    fn new(graph: Graph) -> Self {
        Self {
            graph: Rc::new(graph),
            root: None,
            live: Vec::new(),
        }
    }

    pub fn action(
        owner: usize,
        steps: &[Step],
        action: &mut [Occurrence],
        routes: &HashMap<usize, Routes>,
    ) -> Self {
        if action.is_empty() {
            return Self::new(Graph {
                owner,
                end: steps.len(),
                edges: Edges::default(),
                gates: HashMap::new(),
                suspended: HashSet::new(),
            });
        }
        action.sort_by_key(|q| q.pc);
        Self::new(Graph::build(owner, steps, routes))
    }

    // FiniteReachability.closure_reuse. If every start is in the old
    // closure we can only visit a subset of it. Reaching the previous
    // root proves the reverse inclusion. Simply sharing a vertex, e.g.
    // a common exit of two branches, is insufficient.
    fn visit(&mut self, starts: &[usize]) {
        let stop = self.root.filter(|_| starts.iter().all(|&s| self.live[s]));
        let mut live = vec![false; self.graph.edges.len()];
        let mut todo = Vec::new();
        let mut trees = 0;
        for &start in starts.iter().rev() {
            if !live[start] {
                trees += 1;
                todo.push(start);
                if self.graph.walk(&mut live, &mut todo, stop) {
                    return;
                }
            }
        }
        // Keep a witness only when one start reached all the others.
        self.root = starts.last().copied().filter(|_| trees == 1);
        self.live = live;
    }

    // ScriptSuffix.exact. Start strictly after each intercepted request.
    // Recompute the cuts for this operation even on a reachability hit.
    pub fn residual(
        &mut self,
        action: &[Occurrence],
        id: usize,
        handler: usize,
    ) -> Rc<[Occurrence]> {
        let mut intercepted = HashSet::new();
        let mut starts = Vec::new();
        for q in action {
            if q.operation == id
                && !q.hidden.contains(&handler)
                && !self.graph.suspended.contains(&q.pc)
                && intercepted.insert(q.pc)
            {
                starts.extend_from_slice(&self.graph.edges[q.pc - self.graph.owner]);
            }
        }
        if intercepted.is_empty() {
            return Rc::from([]);
        }
        self.visit(&starts);
        Origin::suffix(&self.graph, action, id, handler, &intercepted, &self.live)
    }
}

// A pending scalar block runs on raw return, before the value arm.
// Both the caller and a captured continuation skip the block itself.
fn successor(pc: usize, step: &Step) -> usize {
    if let Step::Handler(op) = step
        && let Control::Resume {
            after: Some(block), ..
        } = op.as_ref()
    {
        return block.end;
    }
    pc + 1
}

#[test]
fn binary_successors_stay_inline_and_spill_in_order() {
    assert_eq!(
        size_of::<Successors>(),
        size_of::<smallvec::SmallVec<[usize; 1]>>()
    );
    let mut row = Successors::new();
    row.push(4);
    row.push(4);
    assert!(!row.spilled());
    row.push(1);
    assert_eq!(row.as_slice(), [4, 4, 1]);
}
