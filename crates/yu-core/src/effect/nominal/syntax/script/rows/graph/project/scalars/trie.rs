//! ScalarTrie.read_join and packedWork_le. Only the variable numbers
//! after renaming are keys. One arena per immutable Boundary.
use super::{Boundary, Id, PortMap, Terms};

#[derive(Default)]
pub(super) enum Sharing {
    #[default]
    Cold,
    Once,
    Indexed(Box<Index>),
    Direct,
}

impl Sharing {
    // Normalize only on repeated reads outside the inline word. A
    // failed join drops the whole auxiliary arena. The original
    // expression, including this request, remains available.
    pub(super) fn read(
        &mut self,
        env: &Boundary,
        unions: &[(Terms, Terms)],
        root: Terms,
        inline: &[Id],
    ) -> Option<Vec<Id>> {
        match self {
            Self::Cold => {
                *self = Self::Once;
                return None;
            }
            Self::Once => *self = Self::Indexed(Box::default()),
            Self::Direct => return None,
            Self::Indexed(_) => {}
        }
        let Self::Indexed(index) = self else {
            unreachable!()
        };
        if !index.extend(env, unions) {
            *self = Self::Direct;
            return None;
        }
        let id = index.resolve(env, root);
        Some(index.tree.read(id, inline))
    }
}

type Root = usize;

#[derive(Default)]
pub(super) struct Index {
    tree: Trie,
    buckets: PortMap<Root>,
    roots: Vec<Root>,
    credit: usize,
}

impl Index {
    fn resolve(&mut self, env: &Boundary, term: Terms) -> Root {
        match term {
            Terms::Union(i) => self.roots[i],
            Terms::Bucket(i) => *self.buckets.entry(i).or_insert_with(|| {
                let mut ids = env.values[&i].clone();
                ids.sort_unstable();
                self.tree.bucket(&ids)
            }),
            Terms::Empty => unreachable!("empty operands are elided"),
        }
    }

    // Each pair refers only to earlier pairs. A long chain therefore
    // needs no native recursion. Count even failed work: trie joins,
    // including recursive calls, cost at most 16 visits per pair
    // amortized. Interleaved large sets can exceed this allowance.
    fn extend(&mut self, env: &Boundary, unions: &[(Terms, Terms)]) -> bool {
        let extra = &unions[self.roots.len()..];
        self.credit = self.credit.saturating_add(extra.len().saturating_mul(16));
        for &(a, b) in extra {
            let x = self.resolve(env, a);
            let y = self.resolve(env, b);
            let Some(id) = self.tree.join(x, y, &mut self.credit) else {
                return false;
            };
            self.roots.push(id);
        }
        true
    }
}

// A fork's children are nonempty and ordered. Their first keys
// determine its split uniquely, so interning needs only the children.
#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Kind {
    Word(usize, u64),
    Fork(Root, Root),
}

#[derive(Clone, Copy)]
struct Node {
    first: usize,
    split: usize,
    kind: Kind,
}

#[derive(Default)]
struct Trie {
    nodes: Vec<Node>,
    ids: rustc_hash::FxHashMap<Kind, Root>,
}

impl Trie {
    fn node(&mut self, first: usize, split: usize, kind: Kind) -> Root {
        *self.ids.entry(kind).or_insert_with(|| {
            self.nodes.push(Node { first, split, kind });
            self.nodes.len() - 1
        })
    }

    fn fork(&mut self, lo: Root, hi: Root) -> Root {
        let first = self.nodes[lo].first;
        let split = 1 << (first ^ self.nodes[hi].first).ilog2();
        self.node(first, split, Kind::Fork(lo, hi))
    }

    fn bucket(&mut self, ids: &[Id]) -> Root {
        let first = ids[0] >> 6;
        let last = ids[ids.len() - 1] >> 6;
        if first == last {
            let bits = ids.iter().fold(0, |bits, i| bits | (1 << (i & 63)));
            return self.node(first, 0, Kind::Word(first, bits));
        }
        let split = 1 << (first ^ last).ilog2();
        let mid = ids.partition_point(|i| (i >> 6) & split == 0);
        let lo = self.bucket(&ids[..mid]);
        let hi = self.bucket(&ids[mid..]);
        self.fork(lo, hi)
    }

    // Omit unary paths. Every recursive step decreases the largest
    // split bit, independently of the size or depth of the graph.
    fn join(&mut self, mut a: Root, mut b: Root, credit: &mut usize) -> Option<Root> {
        *credit = credit.checked_sub(1)?;
        if a == b {
            return Some(a);
        }
        if self.nodes[a].split < self.nodes[b].split {
            std::mem::swap(&mut a, &mut b);
        }
        let (x, y) = (self.nodes[a], self.nodes[b]);
        // The keys omit six bits, so doubling the split cannot overflow.
        let diff = x.first ^ y.first;
        if diff != 0 && diff >= 2 * x.split {
            return Some(if x.first < y.first {
                self.fork(a, b)
            } else {
                self.fork(b, a)
            });
        }
        if x.split > y.split {
            let Kind::Fork(lo, hi) = x.kind else {
                unreachable!()
            };
            return if y.first & x.split == 0 {
                let left = self.join(lo, b, credit)?;
                Some(self.fork(left, hi))
            } else {
                let right = self.join(hi, b, credit)?;
                Some(self.fork(lo, right))
            };
        }
        match (x.kind, y.kind) {
            (Kind::Word(k, u), Kind::Word(_, v)) => Some(self.node(k, 0, Kind::Word(k, u | v))),
            (Kind::Fork(l, r), Kind::Fork(s, t)) => {
                let lo = self.join(l, s, credit)?;
                let hi = self.join(r, t, credit)?;
                Some(self.fork(lo, hi))
            }
            _ => unreachable!("equal splits"),
        }
    }

    fn read(&self, id: Root, mut inline: &[Id]) -> Vec<Id> {
        let mut out = Vec::new();
        self.visit(id, &mut |i| {
            while let Some((&j, rest)) = inline.split_first() {
                if j > i {
                    break;
                }
                if j < i {
                    out.push(j);
                }
                inline = rest;
            }
            out.push(i);
        });
        out.extend_from_slice(inline);
        out
    }

    fn visit(&self, id: Root, emit: &mut impl FnMut(Id)) {
        match self.nodes[id].kind {
            Kind::Word(k, mut bits) => {
                while bits != 0 {
                    emit(k << 6 | bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                }
            }
            Kind::Fork(lo, hi) => {
                self.visit(lo, emit);
                self.visit(hi, emit);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Batch;
    use super::*;
    use crate::effect::nominal::syntax::script::rows::graph::Graph;

    #[test]
    fn sparse_joins_have_one_root_per_set_and_merge_inline_ids_in_order() {
        let mut tree = Trie::default();
        let keys = [0, 1, 63, 64, 255, 1 << (usize::BITS - 1), usize::MAX];
        let sets: Vec<Vec<_>> = (0..1 << keys.len())
            .map(|mask| {
                keys.iter()
                    .enumerate()
                    .filter_map(|(i, &x)| (mask & (1 << i) != 0).then_some(x))
                    .collect()
            })
            .collect();
        let roots: Vec<_> = sets[1..].iter().map(|xs| tree.bucket(xs)).collect();
        for (a, &left) in roots.iter().enumerate() {
            for (b, &right) in roots.iter().enumerate() {
                let mask = (a + 1) | (b + 1);
                let mut budget = 2 * keys.len();
                let joined = tree.join(left, right, &mut budget).unwrap();
                assert_eq!(joined, roots[mask - 1]);
                assert_eq!(tree.read(joined, &[]), sets[mask]);
                assert_eq!(tree.read(left, &sets[b + 1]), sets[mask]);
            }
        }
    }

    #[test]
    fn every_prefix_of_a_long_renamed_chain_reuses_the_same_word() {
        let mut g = Graph::default();
        let mut env = Boundary::default();
        let mut batch = Batch::default();
        const N: usize = 8192;
        for i in 0..N {
            g.port();
            if i > 0 {
                g.ports[i].before.push(i - 1);
            }
            env.values.insert(i, vec![usize::MAX]);
        }
        // The first overflow is one bucket. Each subsequent prefix
        // creates exactly one new pair, even after the first 64 bits.
        for i in 0..N {
            assert_eq!(batch.project(&env, &g, i).0, [usize::MAX]);
        }
        let Sharing::Indexed(index) = &batch.sharing else {
            panic!()
        };
        assert_eq!(index.buckets.len(), N - 64);
        assert_eq!(index.roots.len(), N - 65);
        assert_eq!(index.roots.len(), batch.unions.len());
        assert_eq!(index.tree.nodes.len(), 1);
        assert_eq!(16 * index.roots.len() - index.credit, N - 65);
        // The reverse order materializes an existing deep expression
        // from scratch without using a recursive call per union.
        let mut reverse = Batch::default();
        for i in (0..N).rev() {
            assert_eq!(reverse.project(&env, &g, i).0, [usize::MAX]);
        }
        let Sharing::Indexed(index) = &reverse.sharing else {
            panic!()
        };
        assert_eq!(index.tree.nodes.len(), 1);
    }

    #[test]
    fn interleaved_buckets_fail_over_without_truncation_or_retry() {
        let mut g = Graph::default();
        let mut env = Boundary::default();
        for i in 0..2 {
            g.port();
            env.values
                .insert(i, (0..256).rev().map(|j| 64 * j + i).collect());
        }
        g.ports[1].before.push(0);
        let mut batch = Batch::default();
        assert_eq!(batch.project(&env, &g, 0), env.scalar(&g, 0));
        assert!(matches!(batch.sharing, Sharing::Once));
        for i in [1, 0, 1] {
            assert_eq!(batch.project(&env, &g, i), env.scalar(&g, i));
            assert!(matches!(batch.sharing, Sharing::Direct));
        }
    }

    #[test]
    fn a_full_inline_word_and_wide_buckets_can_overlap() {
        let mut g = Graph::default();
        let mut env = Boundary::default();
        for _ in 0..3 {
            g.port();
        }
        env.values.insert(0, (0..64).rev().collect());
        env.values.insert(1, vec![usize::MAX, 10, 10, 72]);
        env.values.insert(2, vec![0, 72, 64, 65]);
        g.ports[2].before.extend([1, 0]);
        let mut batch = Batch::default();
        for i in [0, 1, 2, 1, 2] {
            assert_eq!(batch.project(&env, &g, i), env.scalar(&g, i));
        }
        assert!(matches!(batch.sharing, Sharing::Indexed(_)));
    }
}
