//! Select string writes on the independent cut. Its edges are fixed.
//! ObservedWave: a failed write can be skipped until a bound observed
//! at its center or index changes. A notification is never a decision.
use super::super::super::casts::Module;
use super::*;
use std::collections::BTreeSet;
use write_bounds::WriteBounds;

type Write = (Id, Id, Id, Option<Id>, Module);

pub(super) fn force_text(live: &mut Graph, evidence: &mut Graph, writes: &mut Vec<Write>) {
    Wave::new(live, evidence).run(writes);
}

struct Wave<'a> {
    live: &'a mut Graph,
    evidence: &'a mut Graph,
    upper: UpperDelta,
    lower: WriteBounds,
    #[cfg(test)]
    visits: usize,
    #[cfg(test)]
    indexed: bool,
}

impl<'a> Wave<'a> {
    fn new(live: &'a mut Graph, evidence: &'a mut Graph) -> Self {
        Self {
            live,
            lower: WriteBounds::new(evidence),
            evidence,
            upper: UpperDelta::default(),
            #[cfg(test)]
            visits: 0,
            #[cfg(test)]
            indexed: false,
        }
    }

    fn run(&mut self, writes: &mut Vec<Write>) {
        // Pay for the index and a possible transpose only after two
        // scans' worth of writes and at least a graph's worth of ports.
        let mut budget = self
            .evidence
            .ports
            .len()
            .max(writes.len().saturating_mul(2));
        self.upper.close(self.evidence);
        let canonical = self.upper.0.is_some();
        loop {
            let n = writes.len();
            if canonical && budget == 0 && n >= 8 {
                self.indexed(writes);
                return;
            }
            writes.retain(|&w| !self.select(w, None));
            if writes.is_empty() || writes.len() == n {
                return;
            }
            budget = budget.saturating_sub(n);
            self.upper.close(self.evidence);
        }
    }

    fn select(
        &mut self,
        (center, index, rhs, old, _): Write,
        mut observer: Option<(&mut Queue, usize)>,
    ) -> bool {
        #[cfg(test)]
        {
            self.visits += 1;
        }
        let text = Bound::scalar(Base::Str);
        if self.lower.read(self.evidence, index) != Bound::RANGE
            && self.evidence.ports[index].upper != Some(Bound::RANGE)
            && self.lower.read(self.evidence, center) != text
            && self.evidence.ports[center].upper != Some(text)
        {
            return false;
        }
        let ports = [Some(index), Some(rhs), Some(center), old];
        let prior = if observer.is_some() {
            ports.map(|p| p.and_then(|i| self.evidence.ports[i].upper))
        } else {
            [None; 4]
        };
        // The reference access already contributed its latent row.
        // The splice callback reads str and writes str on every call.
        for graph in [&mut *self.live, &mut *self.evidence] {
            if let Some(read) = old {
                graph.annotate(read, text);
            }
            graph.require(index, Bound::RANGE);
            graph.require(rhs, text);
            graph.require(center, text);
            graph.supply(center, text);
        }
        self.lower.supply_text(center, old);
        for (port, before) in ports.into_iter().zip(prior) {
            if let Some(i) = port {
                if let Some((q, cursor)) = &mut observer {
                    // The canonical pass is closed on the same edges.
                    // An unchanged cap need not rescan a shared fan-in.
                    if self.evidence.ports[i].upper == before {
                        continue;
                    }
                    q.wake(i, Some(*cursor));
                }
                self.upper.changed(self.evidence, i);
            }
        }
        true
    }

    fn indexed(&mut self, writes: &mut Vec<Write>) {
        #[cfg(test)]
        {
            self.indexed = true;
        }
        self.lower.watch(self.evidence);
        let mut q = Queue::new(writes);
        let mut remaining = writes.len();
        loop {
            let before = remaining;
            while let Some(j) = q.now.pop_first() {
                if self.select(writes[j], Some((&mut q, j))) {
                    q.done[j] = true;
                    remaining -= 1;
                    // Lower reads of later writes in this wave see
                    // the new text even through chains and cycles.
                    self.lower.flush(|i| q.wake(i, Some(j)));
                }
            }
            if remaining == 0 || remaining == before {
                break;
            }
            std::mem::swap(&mut q.now, &mut q.next);
            // Only now can a cap cross an edge.
            self.upper.resume(self.evidence, |i| q.wake(i, None));
        }
        let mut done = q.done.into_iter();
        writes.retain(|_| !done.next().unwrap());
    }
}

struct Queue {
    readers: PortMap<ProductLinks>,
    done: Vec<bool>,
    now: BTreeSet<usize>,
    next: BTreeSet<usize>,
}

impl Queue {
    fn new(writes: &[Write]) -> Self {
        let mut readers = PortMap::<ProductLinks>::default();
        for (j, &(center, index, ..)) in writes.iter().enumerate() {
            readers.entry(center).or_default().push(j);
            if index != center {
                readers.entry(index).or_default().push(j);
            }
        }
        Self {
            readers,
            done: vec![false; writes.len()],
            now: (0..writes.len()).collect(),
            next: BTreeSet::new(),
        }
    }

    fn wake(&mut self, i: Id, cursor: Option<usize>) {
        if let Some(js) = self.readers.get(&i) {
            for &j in js {
                if !self.done[j] && cursor != Some(j) {
                    if cursor.is_some_and(|at| j < at) {
                        self.next.insert(j);
                    } else {
                        self.now.insert(j);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
