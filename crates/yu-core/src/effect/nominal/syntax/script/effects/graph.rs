//! Control-flow overapproximation for resumptions. A nested wrapped
//! call can run the action suffix, value arms and operation arms again.
//! Keep return addresses separate from the normal fall-through edge.
use super::*;
mod origin;
pub(super) use origin::Origin;
mod reinstall;
pub(super) use reinstall::{Reinstall, Suffix};
mod order;
pub(super) use order::Before;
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
        // Graph::action sorted by PC. Test only sites where an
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

// Ordinary instructions fall through to a single successor. Keep that
// edge in the row itself. Preserve order and duplicates at branches.
type Successors = smallvec::SmallVec<[usize; 1]>;

pub(super) struct Graph {
    owner: usize,
    end: usize,
    edges: Vec<Successors>,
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
            edges: edges.into_iter().map(Successors::from_vec).collect(),
            gates: HashMap::new(),
            suspended: HashSet::new(),
        };
        Origin::publish(Rc::new(g), sends);
    }

    pub fn action(
        owner: usize,
        steps: &[Step],
        action: &mut [Occurrence],
        routes: &HashMap<usize, Routes>,
    ) -> Self {
        if action.is_empty() {
            return Self {
                owner,
                end: steps.len(),
                edges: Vec::new(),
                gates: HashMap::new(),
                suspended: HashSet::new(),
            };
        }
        action.sort_by_key(|q| q.pc);
        Self::build(owner, steps, routes)
    }

    fn reach(&self, todo: Vec<usize>) -> Vec<bool> {
        self.reach_until(todo, |_| false)
    }

    fn reach_until(&self, mut todo: Vec<usize>, stop: impl Fn(usize) -> bool) -> Vec<bool> {
        let mut live = vec![false; self.edges.len()];
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut live[i], true) && !stop(i) {
                todo.extend(&self.edges[i]);
            }
        }
        live
    }

    // A total interception transfers control to an arm. The strict
    // suffix is already published at each bare resume site, even if
    // the continuation escapes. Keep the original occurrence in the
    // conservative effect row, but do not infer a sequence from that
    // PC to its own resumption. Reinstalls may reenter the action, and
    // summarized calls and guarded arms can fall through.
    pub fn record_suspended(
        &self,
        steps: &[Step],
        action: &[Occurrence],
        covered: &HashSet<usize>,
        routes: &mut Routes,
    ) {
        if action.len() < 2 || covered.is_empty() || self.edges.len() < 2 {
            return;
        }
        let mut cuts = HashSet::new();
        for q in action.iter() {
            if q.pc < self.end
                && covered.contains(&q.operation)
                && !q.hidden.contains(&self.owner)
                && matches!(&steps[q.pc], Step::Handler(op) if matches!(op.as_ref(),
                    Control::Perform(send) if send.operation == q.operation))
            {
                cuts.insert(q.pc - self.owner);
            }
        }
        if cuts.is_empty()
            || steps[self.end..].iter().any(|step| {
                matches!(step, Step::Handler(op) if matches!(op.as_ref(),
                Control::Resume { owner, wrap: true, .. } if *owner == self.owner))
            })
        {
            return;
        }
        let direct = self.reach_until(vec![1], |i| cuts.contains(&i));
        let original = self.reach(vec![1]);
        for q in action {
            if q.pc >= self.end {
                continue;
            }
            let index = q.pc - self.owner;
            if direct[index] && cuts.contains(&index) {
                routes.pending.insert(q.operation);
            } else if original[index] && !direct[index] {
                routes.suspended.push(q.pc);
            }
        }
    }

    pub(super) fn build(owner: usize, steps: &[Step], routes: &HashMap<usize, Routes>) -> Self {
        let mut g = Self {
            owner,
            end: steps.len(),
            edges: vec![Successors::new(); steps.len() - owner],
            gates: HashMap::new(),
            suspended: HashSet::new(),
        };
        let mut returns = HashMap::new();
        let mut entries = HashMap::new();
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
                            g.edges[pc - owner].push(ret);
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
            for edge in g.edges.iter_mut().flatten() {
                if let Some(&entry) = entries.get(edge) {
                    *edge = entry;
                }
            }
            for (pc, entry) in entries {
                g.edges[entry].push(pc);
            }
        }
        g
    }

    fn edge(&mut self, from: usize, to: usize) {
        if self.owner < to && to < self.end {
            self.edges[from - self.owner].push(to - self.owner);
        }
    }

    fn vertex(&mut self) -> usize {
        let i = self.edges.len();
        self.edges.push(Successors::new());
        i
    }

    // Factor fan-out through one vertex per (owner, operation, direction),
    // and one common return vertex. Avoid a product of sites and arms.
    fn link(
        &mut self,
        routes: &Routes,
        h: &Code,
        entries: &mut HashMap<usize, usize>,
        steps: &[Step],
    ) -> usize {
        let mut hubs = HashMap::new();
        for arm in &h.clauses {
            let (handle, _) = *hubs
                .entry(arm.operation)
                .or_insert_with(|| (self.vertex(), self.vertex()));
            self.edges[handle].push(arm.entry - self.owner);
        }
        for site in &routes.intercepted {
            let (handle, resume) = hubs[&site.op];
            let pc = site.pc - self.owner;
            let from = if site.entry_only {
                if let Some(slot) = site.slot {
                    self.gates.entry(site.pc).or_default().push((slot, handle));
                }
                *entries.entry(pc).or_insert_with(|| self.vertex())
            } else {
                pc
            };
            self.edges[from].push(handle);
            // A wrapped call may continue *inside* the procedure.
            self.edges[resume].push(if site.packed {
                pc
            } else {
                successor(site.pc, &steps[site.pc]) - self.owner
            });
        }
        let ret = self.vertex();
        if h.after < self.end {
            self.edges[ret].push(h.after - self.owner);
        }
        for &(call, op) in &routes.wraps {
            let (_, resume) = hubs[&op];
            self.edges[call - self.owner].push(resume);
            self.edges[ret].push(successor(call, &steps[call]) - self.owner);
        }
        ret
    }

    // ScriptSuffix.exact. Start strictly after each intercepted request.
    // Share this traversal across all arms of a given operation.
    pub fn residual(
        self: &Rc<Self>,
        action: &[Occurrence],
        id: usize,
        handler: usize,
    ) -> Rc<[Occurrence]> {
        let intercepted: HashSet<_> = action
            .iter()
            .filter(|q| {
                q.operation == id && !q.hidden.contains(&handler) && !self.suspended.contains(&q.pc)
            })
            .map(|q| q.pc)
            .collect();
        if intercepted.is_empty() {
            return Rc::from([]);
        }
        let live = self.successors(intercepted.iter().copied());
        Origin::suffix(self, action, id, handler, &intercepted, &live)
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
