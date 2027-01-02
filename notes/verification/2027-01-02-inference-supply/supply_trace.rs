// Observation only. A tag survives a fork, but never a truncate + append.
use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

fn fresh() -> usize {
    static NEXT: AtomicUsize = AtomicUsize::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

pub(super) struct Branch {
    family: usize,
    branch: usize,
    tags: Vec<usize>,
}

impl Default for Branch {
    fn default() -> Self {
        let family = fresh();
        Self {
            family,
            branch: family,
            tags: Vec::new(),
        }
    }
}

impl Clone for Branch {
    fn clone(&self) -> Self {
        Self {
            family: self.family,
            branch: fresh(),
            tags: self.tags.clone(),
        }
    }
}

impl Branch {
    pub(super) fn birth(&mut self, i: Id) {
        self.tags.truncate(i);
        assert_eq!(self.tags.len(), i);
        self.tags.push(fresh());
    }
}

pub(super) fn mask(b: Bound) -> usize {
    let mut m = (b.unit as usize) << 5 | (b.range as usize) << 6;
    for (bit, a) in [Base::Int, Base::Rat, Base::Float, Base::Bool, Base::Str]
        .into_iter()
        .enumerate()
    {
        m |= (b.scalars.contains(a) as usize) << bit;
    }
    m
}

impl Graph {
    pub(super) fn trace_supply(&self, kind: &str, extra: Vec<usize>) {
        let mut data = vec![self.ports.len()];
        for (i, p) in self.ports.iter().enumerate() {
            let alt = self.assumed.alternatives.get(i).copied().flatten();
            let edges = &self.before[i];
            data.extend([
                self.audit.tags[i],
                mask(p.lower),
                alt.map_or(0, |b| 1 + mask(b)),
                edges.len(),
            ]);
            data.extend_from_slice(edges);
        }
        data.extend(extra);
        eprintln!(
            "STATE {kind} {} {} {} {}",
            self.audit.family,
            self.audit.branch,
            self.probing as u8,
            format_args!("{data:?}")
        );
    }
}
