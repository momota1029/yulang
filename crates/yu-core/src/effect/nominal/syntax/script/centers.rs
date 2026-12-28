//! §6.5, Fresh.ScriptCenters. A fixed parameter flows both ways through
//! transfers, including every possible result of a handler. In contrast,
//! a spread constructs a new list and has no edge to its input.
use super::*;

// Yulang.PackedCenterEdges. Each link holds a destination and the
// previous one-based head. Zero ends the chain. A visited position no
// longer needs its adjacency, only the target to check on a repeat visit.
#[derive(Clone, Copy)]
enum Head {
    Open(usize),
    Seen(Base),
}

enum Heads {
    Dense(Vec<Head>),
    Sparse(rustc_hash::FxHashMap<usize, Head>),
}

impl Heads {
    fn build(
        registers: usize,
        transfers: usize,
        edges: impl DoubleEndedIterator<Item = (usize, usize)>,
    ) -> (Self, Vec<(usize, usize)>) {
        // At most two endpoints per transfer. Avoid clearing a whole
        // scalar program for a handful of lists.
        let mut heads = if registers <= transfers.saturating_mul(4) {
            Self::Dense(vec![Head::Open(0); registers])
        } else {
            Self::Sparse(Default::default())
        };
        let mut links = Vec::with_capacity(2 * transfers);
        // Prepend in reverse to preserve the order of both direct and
        // weak transfers, including duplicate edges and self-loops.
        for (i, j) in edges.rev() {
            heads.push(&mut links, j, i);
            heads.push(&mut links, i, j);
        }
        (heads, links)
    }

    fn at(&mut self, i: usize) -> &mut Head {
        match self {
            Self::Dense(slots) => &mut slots[i],
            Self::Sparse(map) => map.entry(i).or_insert(Head::Open(0)),
        }
    }

    fn push(&mut self, links: &mut Vec<(usize, usize)>, i: usize, j: usize) {
        let Head::Open(first) = self.at(i) else {
            unreachable!("all edges precede propagation")
        };
        links.push((j, *first));
        *first = links.len();
    }
}

fn neighbors(links: &[(usize, usize)], mut head: usize) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        let (j, next) = links[head.checked_sub(1)?];
        head = next;
        Some(j)
    })
}

impl Driver<'_> {
    pub(super) fn resolve_centers(
        &mut self,
        site: &Node,
        flow: &mut Vec<(usize, usize)>,
    ) -> Check<()> {
        let replacements = std::mem::take(&mut self.weak.replacements);
        if self.list_roots.is_empty()
            || (self.list_links.is_empty() && self.weak.ties.is_empty() && replacements.is_empty())
        {
            flow.extend(replacements);
            return Ok(());
        }
        // A delayed builder may now be a scalar instruction.
        let list = |i: usize| matches!(self.publish[i], Event::List { .. });
        let mut todo = std::mem::take(&mut self.list_roots);
        todo.retain(|&(i, _)| list(i));
        #[cfg(test)]
        {
            // Differential check against scanning resolved writers. Run it
            // before propagation mutates casts, including on delayed copies.
            let expected: Vec<_> = (0..self.publish.len())
                .filter(|&i| list(i))
                .filter_map(|i| self.fixed_list(i).map(|b| (i, b)))
                .collect();
            let mut seeded = todo.clone();
            seeded.sort_unstable_by_key(|&(i, _)| i);
            assert_eq!(seeded, expected);
        }
        if todo.is_empty() {
            flow.extend(replacements);
            return Ok(());
        }
        // Each use of the bare empty literal is fresh. Its aliases
        // have separate builders when the value restriction applies.
        let edges = self
            .list_links
            .iter()
            .chain(&self.weak.ties)
            .copied()
            .filter(|&(i, j)| {
                list(i) && list(j) && !self.general_empty(i) && !self.general_empty(j)
            });
        let (mut heads, links) = Heads::build(self.publish.len(), self.list_links.len(), edges);
        while let Some((i, target)) = todo.pop() {
            let first = match std::mem::replace(heads.at(i), Head::Seen(target)) {
                Head::Open(first) => first,
                Head::Seen(old) if old == target => continue,
                Head::Seen(_) => return Err(mismatch(site)),
            };
            if let Some(capture) = &mut self.cps {
                capture.pins.insert(i, target);
            }
            let start = todo.len();
            todo.extend(neighbors(&links, first).map(|j| (j, target)));
            let linked = |src| todo[start..].iter().any(|&(j, _)| src == j);
            // Only the original builders need to convert elements.
            // Transfers copy the immutable chunk unchanged.
            if let Some(pc) = self.list_writer(i).and_then(lists::Writer::builder) {
                use crate::recursive::branch::lists::Op as ListOp;
                let Step::List(writer) = &mut self.steps[pc] else {
                    unreachable!("resolved list builder")
                };
                // An alias from [..xs] is itself a builder. Only a
                // linked copy can rely on the type of its source.
                if matches!(writer.op, ListOp::Select { .. } | ListOp::Concat(_))
                    || matches!(writer.op, ListOp::Alias(src) if linked(src))
                    || matches!(writer.op, ListOp::Trim { source, .. } if linked(source))
                    || matches!(writer.op, ListOp::Append(a, b)
                        if linked(a) || linked(b))
                {
                    writer.cast = None;
                } else if let Some(old) = writer.cast {
                    if old != target {
                        return Err(mismatch(site));
                    }
                } else {
                    self.cast_list(i, pc, target);
                }
            }
        }
        // §4b.1, §6.5. Unfixed elements admit each replacement as a
        // new lower bound, including in flat columns. At a pinned
        // destination the VM checks the item against the fixed mask
        // and performs any numeric widening at the store.
        flow.extend(
            replacements
                .into_iter()
                .filter(|&(_, dst)| !matches!(heads.at(dst), Head::Seen(_))),
        );
        Ok(())
    }
}

#[test]
fn packed_neighbors_match_the_ordered_transfer_graph() {
    // Exhaust all four-edge sequences on three positions. Exercise both
    // tables and an isolated fourth position. Only the first two edges
    // count toward the allocation estimate, as with additional weak ties.
    for mut code in 0..9usize.pow(4) {
        let mut reference = [const { Vec::new() }; 4];
        let edges: [_; 4] = std::array::from_fn(|_| {
            let (i, j) = (code % 3, code / 3 % 3);
            code /= 9;
            reference[i].push(j);
            reference[j].push(i);
            (i, j)
        });
        for registers in [4, 1_000] {
            let (mut heads, links) = Heads::build(registers, 2, edges.into_iter());
            for (i, expected) in reference.iter().enumerate() {
                let Head::Open(first) = *heads.at(i) else {
                    panic!("unvisited position")
                };
                assert!(neighbors(&links, first).eq(expected.iter().copied()));
            }
        }
    }
}
