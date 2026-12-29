//! Split action reachability at the first total interception.
use super::*;

impl Graph {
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
        let mut cuts = action.iter().filter_map(|q| {
            (q.pc < self.end
                && covered.contains(&q.operation)
                && !q.hidden.contains(&self.owner)
                && matches!(&steps[q.pc], Step::Handler(op) if matches!(op.as_ref(),
                    Control::Perform(send) if send.operation == q.operation)))
            .then(|| q.pc - self.owner)
        });
        let Some(first) = cuts.next() else {
            return;
        };
        if steps[self.end..].iter().any(|step| {
            matches!(step, Step::Handler(op) if matches!(op.as_ref(),
                Control::Resume { owner, wrap: true, .. } if *owner == self.owner))
        }) {
            return;
        }
        let access = classify(&self.edges, std::iter::once(first).chain(cuts));
        for q in action {
            if q.pc >= self.end {
                continue;
            }
            match access[q.pc - self.owner] {
                Access::First => {
                    routes.pending.insert(q.operation);
                }
                Access::Suspended => routes.suspended.push(q.pc),
                _ => {}
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Unseen,
    Cut,
    Direct,
    First,
    Suspended,
}

// First exhaust the paths that stop at cuts. Every remaining reachable
// vertex lies beyond one of those first cuts. A path back into the direct
// region adds nothing: its exits have already been explored or deferred.
fn classify(edges: &Edges, cuts: impl Iterator<Item = usize>) -> Vec<Access> {
    let mut access = vec![Access::Unseen; edges.len()];
    for i in cuts {
        access[i] = Access::Cut;
    }
    let mut direct = vec![1];
    let mut deferred = Vec::new();
    while let Some(i) = direct.pop() {
        match access[i] {
            Access::Unseen => {
                access[i] = Access::Direct;
                direct.extend_from_slice(&edges[i]);
            }
            Access::Cut => {
                access[i] = Access::First;
                deferred.extend_from_slice(&edges[i]);
            }
            _ => {}
        }
    }
    while let Some(i) = deferred.pop() {
        if matches!(access[i], Access::Unseen | Access::Cut) {
            access[i] = Access::Suspended;
            deferred.extend_from_slice(&edges[i]);
        }
    }
    access
}

#[test]
fn first_interceptions_and_suspended_sites_match_two_reachability_queries() {
    // Every directed graph on three vertices, including self loops and
    // alternate paths around a cut. Scan to a fixed point independently.
    for graph in 0u16..512 {
        let mut edges = Edges::new(3);
        for i in 0..3 {
            for j in 0..3 {
                if graph & (1 << (3 * i + j)) != 0 {
                    edges.push(i, j);
                }
            }
        }
        for mask in 0u8..8 {
            let cut = |i: usize| mask & (1 << i) != 0;
            let access = classify(&edges, (0..3).filter(|&i| cut(i)));
            let reach = |stop: bool| {
                let mut seen = [false, true, false];
                loop {
                    let prior = seen;
                    for i in 0..3 {
                        if prior[i] && !(stop && cut(i)) {
                            for (j, visited) in seen.iter_mut().enumerate() {
                                *visited |= graph & (1 << (3 * i + j)) != 0;
                            }
                        }
                    }
                    if prior == seen {
                        return seen;
                    }
                }
            };
            let direct = reach(true);
            let all = reach(false);
            for i in 0..3 {
                assert_eq!(access[i] == Access::First, direct[i] && cut(i));
                assert_eq!(access[i] == Access::Suspended, all[i] && !direct[i]);
            }
        }
    }
}
