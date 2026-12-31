//! Dependency-first propagation for ports and effect tails. See
//! Yulang.SccSweepCorrect and Yulang.SccNormalize for the reference pass,
//! and Yulang.RustSweep for the generated component decision.

use super::{Id, Predecessors};
use crate::recursive::graph::{Schedule, transpose};

mod decision;

#[cfg(test)]
mod tests;

pub(super) fn collapse(edges: &mut [Predecessors], seeded: &[bool]) -> Vec<Id> {
    let groups = Schedule::new(edges, None);
    let mut roots: Vec<_> = (0..edges.len()).collect();
    let mut active = vec![false; edges.len()];
    let mut ordered = true;
    let mut scratch = Vec::new();

    // Every external predecessor is final. Internal edges still point
    // to inactive members, as do edges to components with no input.
    for group in groups.iter() {
        let members = group.as_ref();
        let leader = members[0];
        let mut input = seeded[leader];
        let mut exits = std::mem::take(&mut edges[leader]);
        exits.retain(|j| {
            if !active[*j] {
                return false;
            }
            *j = roots[*j];
            true
        });
        for &i in &members[1..] {
            input |= seeded[i];
            for j in edges[i].drain(..) {
                if active[j] {
                    exits.push(roots[j]);
                }
            }
        }
        let selected = decision::select(leader, input, &exits);
        for &i in members {
            roots[i] = selected.root;
            active[i] = selected.live;
        }
        if selected.store {
            ordered = ordered && prepare(edges.len(), &mut exits, &mut scratch);
            edges[leader] = exits;
        }
    }

    if !ordered {
        normalize(edges);
    }
    roots
}

/// See SccHybrid.prepare. An already ordered row is final. Scan words
/// only where the word count is covered by the incoming edges. If this
/// fails for any row, do a single graph-wide scatter at the end.
fn prepare(n: usize, row: &mut Predecessors, scratch: &mut Vec<u64>) -> bool {
    if row.windows(2).all(|w| w[0] < w[1]) {
        return true;
    }
    let words = n.div_ceil(64);
    if row.len() < words {
        return false;
    }
    scratch.resize(words, 0);
    for &j in &*row {
        scratch[j / 64] |= 1 << (j % 64);
    }
    row.clear();
    for (index, slot) in scratch.iter_mut().enumerate() {
        let mut word = std::mem::take(slot);
        while word != 0 {
            row.push(index * 64 + word.trailing_zeros() as usize);
            word &= word - 1;
        }
    }
    true
}

/// Enumerate the destination buckets in increasing order. Repeated
/// emissions to one output row need just a comparison with its last item.
/// Keep the existing per-row allocations, including for high fan-out.
fn normalize(edges: &mut [Predecessors]) {
    let (offsets, sources) = transpose(edges);
    for row in &mut *edges {
        row.clear();
    }
    for (j, bounds) in offsets.windows(2).enumerate() {
        for &i in &sources[bounds[0]..bounds[1]] {
            if edges[i].last() != Some(&j) {
                edges[i].push(j);
            }
        }
    }
}
