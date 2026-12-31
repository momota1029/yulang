//! A chain of optional record extensions reaches the same spread tail
//! through both sides of later joins. Cache a completed positive scan
//! only within the projection of one root of an immutable graph.
use super::*;

#[derive(Default)]
pub(super) struct Scans {
    tails: PortMap<Completed>,
    arrows: usize,
    #[cfg(test)]
    bypass: bool,
    #[cfg(test)]
    reused: bool,
}

struct Completed {
    depth: usize,
    cost: usize,
}

impl Scans {
    // An arrow may append input or row observations. Repeating those
    // observations in order is significant, even under several products.
    pub(super) fn arrow(&mut self) {
        self.arrows += 1;
    }
}

impl Boundary {
    pub(super) fn scan_tail(
        &mut self,
        series: &mut Series<'_>,
        tail: Id,
        left: &mut usize,
        depth: usize,
    ) -> Option<()> {
        #[cfg(test)]
        if self.spread_scans.bypass {
            return self.scan_with(series, tail, true, left, depth);
        }
        // Positive data visits only install deterministic entries by port
        // (origins, packed heads and alternatives). All are already present.
        // Charge the same tree budget. A deeper path must check its depth.
        if let Some(prior) = self.spread_scans.tails.get(&tail)
            && depth <= prior.depth
        {
            *left = left.checked_sub(prior.cost)?;
            #[cfg(test)]
            {
                self.spread_scans.reused = true;
            }
            return Some(());
        }
        let arrows = self.spread_scans.arrows;
        let before = *left;
        self.scan_with(series, tail, true, left, depth)?;
        if arrows == self.spread_scans.arrows {
            self.spread_scans.tails.insert(
                tail,
                Completed {
                    depth,
                    cost: before - *left,
                },
            );
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn product(g: &mut Graph, v: Id) -> Id {
        let id = g.port();
        g.product(id, [(Field::Name("text".into()), v)].into(), true);
        id
    }

    #[test]
    fn conditional_extensions_preserve_the_expanded_projection_budget() {
        for count in [4, 12] {
            let mut g = Graph::default();
            let id = g.literal(Bound::scalar(Base::Int));
            let mut current = product(&mut g, id);
            for index in 0..count {
                let extended = g.port();
                let key = Field::Name(format!("k{index}"));
                g.spread(extended, current, [(key, id)].into());
                let join = g.port();
                g.flow(current, join);
                g.flow(extended, join);
                current = join;
            }
            assert_eq!(g.solve(), Some(true));
            let mut original = Boundary::new(&g, current);
            original.spread_scans.bypass = true;
            let mut optimized = Boundary::new(&g, current);
            let mut left = TREE_LIMIT;
            let mut direct = TREE_LIMIT;
            let expected = original.scan(&g, current, true, &mut direct, 0);
            let actual = optimized.scan(&g, current, true, &mut left, 0);
            assert_eq!(actual, expected);
            assert_eq!(expected.is_some(), count == 4);
            assert!(optimized.spread_scans.reused);
            if actual.is_some() {
                assert_eq!(left, direct);
                assert_eq!(optimized.origins, original.origins);
                assert_eq!(
                    format!("{:?}", optimized.read(&g, current, true)),
                    format!("{:?}", original.read(&g, current, true))
                );
            }
        }
    }

    #[test]
    fn a_repeated_tail_costs_the_same_and_still_checks_deeper_paths() {
        let mut g = Graph::default();
        let name = g.port();
        let a = product(&mut g, name);
        let b = product(&mut g, name);
        let tail = g.port();
        g.product(tail, Product::new(), false);
        g.product_inputs.insert(tail, smallvec::smallvec![a, b]);
        let mut env = Boundary::default();
        let mut left = TREE_LIMIT;
        let mut series = Series::new(&g);
        env.scan_tail(&mut series, tail, &mut left, 3).unwrap();
        let cost = env.spread_scans.tails[&tail].cost;
        assert_eq!(cost, 5);
        for depth in [1, 3, 5, 126, 127, 128] {
            for fuel in [cost - 1, cost, cost + 1] {
                let mut direct = Boundary::default();
                let (mut left, mut other) = (fuel, fuel);
                let result = env.scan_tail(&mut series, tail, &mut left, depth);
                assert_eq!(result, direct.scan(&g, tail, true, &mut other, depth));
                if result.is_some() {
                    assert_eq!(left, other);
                    assert_eq!(env.origins, direct.origins);
                    assert_eq!(
                        format!("{:?}", env.read(&g, tail, true)),
                        format!("{:?}", direct.read(&g, tail, true))
                    );
                }
            }
        }
    }

    #[test]
    fn a_function_in_a_nested_record_keeps_every_input_observation() {
        let mut g = Graph::default();
        let input = g.port();
        let result = g.port();
        let row = g.row();
        let function = g.arrow(input, result, row);
        let inner = product(&mut g, function);
        let tail = product(&mut g, inner);
        let mut env = Boundary::default();
        let mut left = TREE_LIMIT;
        let mut series = Series::new(&g);
        for _ in 0..2 {
            env.scan_tail(&mut series, tail, &mut left, 1).unwrap();
        }
        assert!(env.spread_scans.tails.is_empty());
        assert_eq!(env.values[&input], [input, input]);
    }
}
