//! Product alternatives use all predecessors, even across capture cuts.
//! Neither the edges nor the product buckets change during one Boundary.
use super::*;

#[derive(Default)]
pub(super) struct Reads {
    walked: bool,
    batch: Option<Box<Batch>>,
    #[cfg(test)]
    direct_edges: usize,
}

impl Reads {
    pub(super) fn read(&mut self, g: &Graph, root: Id) -> Vec<Id> {
        let mut products = Vec::new();
        if g.product_bounds.len() > u64::BITS as usize
            || shallow(g, root)
            || !std::mem::replace(&mut self.walked, true)
        {
            visit(
                root,
                |k| &g.before[k],
                |k| {
                    #[cfg(test)]
                    {
                        self.direct_edges += g.before[k].len();
                    }
                    if let Some(ids) = g.product_bounds.get(&k) {
                        products.extend_from_slice(ids);
                    }
                },
            );
        } else {
            self.batch
                .get_or_insert_default()
                .collect(g, root, &mut products);
        }
        // Recursive scans must see each ID once, in the original order.
        products.sort_unstable();
        products.dedup();
        products
    }
}

#[derive(Default)]
struct Batch {
    cones: Cones<u64>,
    slots: smallvec::SmallVec<[Id; 4]>,
}

impl Batch {
    fn collect(&mut self, g: &Graph, root: Id, products: &mut Vec<Id>) {
        // OutputShare.Frontier. A vertex contributes locally only once,
        // so each bit names one reachable bucket, regardless of its width.
        let mut bits = self.cones.read(
            root,
            |k| &g.before[k],
            |k| {
                if !g.product_bounds.contains_key(&k) {
                    return 0;
                }
                let slot = self.slots.len();
                self.slots.push(k);
                1 << slot
            },
            |x, y| *x |= y,
        );
        while bits != 0 {
            let k = self.slots[bits.trailing_zeros() as usize];
            products.extend_from_slice(&g.product_bounds[&k]);
            bits &= bits - 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_alternatives_match_direct_reads_on_all_three_port_graphs() {
        for mask in 0..512 {
            let mut g = Graph::default();
            for _ in 0..3 {
                g.port();
            }
            for i in 0..3 {
                for j in 0..3 {
                    if mask & (1 << (3 * i + j)) != 0 {
                        g.before.push(i, j);
                    }
                }
            }
            g.product_bounds.insert(0, vec![8, 4, 4]);
            g.product_bounds.insert(2, vec![5, 4]);
            let mut reads = Reads::default();
            for root in [1, 2, 0, 2, 1, 0] {
                let direct = Reads::default().read(&g, root);
                assert_eq!(reads.read(&g, root), direct, "mask {mask}, root {root}");
            }
        }
    }

    #[test]
    fn alternatives_use_the_last_bit_then_fall_back_for_wider_tables() {
        for width in [64, 65] {
            let mut g = Graph::default();
            for i in 0..width {
                let id = g.port();
                g.product_bounds.insert(id, vec![width - i - 1, 0]);
            }
            let root = g.port();
            g.before.extend(root, 0..width);
            let mut reads = Reads::default();
            let expected: Vec<_> = (0..width).collect();
            assert_eq!(reads.read(&g, root), expected);
            assert!(reads.batch.is_none());
            assert_eq!(reads.read(&g, root), expected);
            assert_eq!(reads.batch.is_some(), width == 64);
        }
    }

    #[test]
    fn scans_share_a_chain_ending_in_a_cycle_even_when_the_only_bucket_is_unrelated() {
        const N: usize = 4096;
        for reachable in [false, true] {
            let mut g = Graph::default();
            g.port();
            for i in 1..=N {
                let id = g.port();
                g.before.push(id, i - 1);
            }
            g.before.push(0, 1);
            let product = g.port();
            g.product(product, Product::new(), true);
            let key = if reachable { 0 } else { g.port() };
            g.product_bounds.insert(key, vec![product, product]);
            let mut env = Boundary::default();
            let mut left = if reachable { 2 * N } else { N };
            for i in 1..=N {
                env.scan(&g, i, true, &mut left, 0).unwrap();
                assert_eq!(
                    env.alternatives.get(&i).map(Vec::as_slice),
                    reachable.then_some([product].as_slice())
                );
            }
            assert_eq!(left, 0);
            // Direct scans would traverse sum(i + 1, i=1..N) edges.
            assert_eq!(env.product_reads.direct_edges, 2);
            let batch = env.product_reads.batch.unwrap();
            assert_eq!(batch.cones.edges, N + 1);
            assert_eq!(batch.slots.len(), usize::from(reachable));
        }
    }
}
