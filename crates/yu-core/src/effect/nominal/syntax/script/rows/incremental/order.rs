//! Exact first-pass component order for a fresh lexical declaration.
use super::insertion::Insertion;
use crate::recursive::graph::Group;

// The caller has verified a fresh insertion. No old row can reach the
// new function. The inserted row uses the new dense indices.
impl Insertion {
    pub(super) fn extend_order(self, old: &[Group], inserted: &[usize]) -> Option<Vec<Group>> {
        let at = self.at;
        if at != 0 && inserted.iter().any(|&target| target != at) {
            return None;
        }

        let cut = self.order_cut(old);
        let shift = |g: &Group| -> Group { g.iter().map(|&i| self.shift(i)).collect() };
        let mut next = Vec::with_capacity(old.len() + 1);
        next.extend(old[..cut].iter().map(shift));
        next.push(smallvec::smallvec![at]);
        next.extend(old[cut..].iter().map(shift));
        Some(next)
    }

    pub(super) fn order_cut(self, old: &[Group]) -> usize {
        // Transpose DFS visits roots in increasing order. Here the new
        // vertex is a root (first, or unreachable from all old vertices)
        // and visits only itself. Old finish times keep their relative order.
        //
        // In reverse finish order each DFS tree starts with its root. Trees
        // rooted at or above the cut contain only vertices at or above it,
        // since all lower vertices were already seen. The first lower root
        // thus marks the cut. Pass two cannot enter the new vertex from an
        // old one, so every old component keeps its exact member order.
        old.iter().position(|g| g[0] < self.at).unwrap_or(old.len())
    }
}

#[test]
fn fresh_insertion_preserves_exact_partition_order() {
    use crate::recursive::graph::partition;

    for bits in 0u16..512 {
        let edges: Vec<Vec<usize>> = (0..3)
            .map(|i| (0..3).filter(|&j| bits & (1 << (3 * i + j)) != 0).collect())
            .collect();
        let old = partition(&edges, std::iter::empty()).members;
        for at in 0..4 {
            let kept: Vec<_> = (0..4).filter(|&i| i != at).collect();
            let mut next = vec![Vec::new(); 4];
            for (i, row) in edges.iter().enumerate() {
                next[kept[i]].extend(row.iter().map(|&j| kept[j]));
            }
            for mask in 0u16..16 {
                next[at] = (0..4).filter(|&j| mask & (1 << j) != 0).collect();
                let expected = partition(&next, std::iter::empty()).members;
                let supported = at == 0 || mask == 0 || mask == 1 << at;
                assert_eq!(
                    Insertion { at }.extend_order(&old, &next[at]),
                    supported.then_some(expected),
                    "graph={bits:09b}, at={at}, row={mask:04b}"
                );
            }
        }
    }
}
