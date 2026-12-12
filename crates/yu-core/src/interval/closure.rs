//! Fresh.Interval.Indexed. Each non-reflexive edge is scheduled once,
//! then composed with previously processed incident edges.

use super::{Edge, Id, Node};
use std::collections::HashSet;

pub(super) struct Closure {
    pub(super) lower: Vec<Vec<Id>>,
    pub(super) upper: Vec<Vec<Id>>,
    seen: HashSet<Edge>,
    #[cfg(test)]
    trials: usize,
}

impl Closure {
    pub(super) fn new(nodes: &[Node], edges: &[Edge]) -> Self {
        // Reflexive edges only decompose into other reflexive edges.
        let reflexive: Vec<_> = (0..nodes.len()).map(|i| vec![i]).collect();
        let mut graph = Self {
            lower: reflexive.clone(),
            upper: reflexive,
            seen: HashSet::new(),
            #[cfg(test)]
            trials: 0,
        };
        graph.extend(nodes, edges);
        graph
    }

    pub(super) fn extend(&mut self, nodes: &[Node], extra: &[Edge]) -> bool {
        self.extend_with(nodes, extra, |_, _| {})
    }

    /// Report each newly installed strict edge, including consequences.
    /// The joint-bound index joins these with already processed pairs.
    pub(super) fn extend_with(
        &mut self,
        nodes: &[Node],
        extra: &[Edge],
        mut installed: impl FnMut(Id, Id),
    ) -> bool {
        let mut enqueue = |stack: &mut Vec<Edge>, x, y| {
            #[cfg(test)]
            {
                self.trials += 1;
            }
            if x != y && self.seen.insert((x, y)) {
                stack.push((x, y));
            }
        };
        let mut stack = Vec::new();
        for &(x, y) in extra {
            enqueue(&mut stack, x, y);
        }
        let changed = !stack.is_empty();
        while let Some((x, y)) = stack.pop() {
            match (nodes[x], nodes[y]) {
                (Node::Field(k, a), Node::Field(l, b)) if k == l => enqueue(&mut stack, a, b),
                (Node::Arr(a, b), Node::Arr(c, d)) => {
                    enqueue(&mut stack, c, a);
                    enqueue(&mut stack, b, d);
                }
                _ => {}
            }
            // Skip the reflexive first entries. Each transitive join
            // fires when its second premise leaves the stack.
            for &a in &self.lower[x][1..] {
                enqueue(&mut stack, a, y);
            }
            for &b in &self.upper[y][1..] {
                enqueue(&mut stack, x, b);
            }
            self.lower[y].push(x);
            self.upper[x].push(y);
            installed(x, y);
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::super::Base::{Bool, Int, Str};
    use super::{Closure, Edge, HashSet, Node};
    use Node::{Any, Arr, Atom, Field, Hole};

    const NODES: [Node; 10] = [
        Atom(Int),
        Atom(Bool),
        Atom(Str),
        Any,
        Arr(0, 1),
        Arr(2, 3),
        Field(0, 4),
        Field(0, 5),
        Field(1, 5),
        Hole(super::super::Variable::Ambient(0)),
    ];

    fn reference(input: &[Edge]) -> HashSet<Edge> {
        let mut known: HashSet<_> = (0..NODES.len()).map(|i| (i, i)).collect();
        known.extend(input);
        loop {
            let prev = known.clone();
            for &(a, b) in &prev {
                for &(c, d) in &prev {
                    if b == c {
                        known.insert((a, d));
                    }
                }
                match (NODES[a], NODES[b]) {
                    (Field(k, x), Field(l, y)) if k == l => {
                        known.insert((x, y));
                    }
                    (Arr(x, y), Arr(u, v)) => {
                        known.extend([(u, x), (y, v)]);
                    }
                    _ => {}
                }
            }
            if prev == known {
                return known;
            }
        }
    }

    // Closed.cost counts each pair of composable, non-reflexive
    // premises once. Compute this from the independent fixed point.
    fn check_cost(graph: &Closure, model: &HashSet<Edge>, inputs: usize) {
        let mut expected = inputs;
        let mut processed = 0;
        for &(x, y) in model {
            if x == y {
                continue;
            }
            processed += 1;
            expected += match (NODES[x], NODES[y]) {
                (Field(k, _), Field(l, _)) if k == l => 1,
                (Arr(..), Arr(..)) => 2,
                _ => 0,
            };
            expected += model.iter().filter(|&&(a, b)| y == a && a != b).count();
        }
        assert_eq!(graph.seen.len(), processed);
        assert_eq!(graph.trials, expected);
        assert!(processed <= NODES.len() * (NODES.len() - 1));
        assert!(expected <= inputs + processed * (NODES.len() + 1));
    }

    #[test]
    fn incremental_closure_matches_naive_fixed_point() {
        let options = [
            (6, 9),
            (9, 7),
            (7, 6),
            (8, 6),
            (4, 9),
            (1, 0),
            (0, 3),
            (3, 1),
        ];
        for mask in 0..256 {
            let input: Vec<_> = options
                .iter()
                .enumerate()
                .filter_map(|(i, e)| (mask & (1 << i) != 0).then_some(*e))
                .collect();
            let (start, extra) = input.split_at(input.len() / 2);
            let mut graph = Closure::new(&NODES, start);
            graph.extend(&NODES, extra);
            let model = reference(&input);
            check_cost(&graph, &model, input.len());
            assert!(!graph.extend(&NODES, &input));
            check_cost(&graph, &model, 2 * input.len());
            for (x, upper) in graph.upper.iter().enumerate() {
                for (y, lower) in graph.lower.iter().enumerate() {
                    assert_eq!(upper.contains(&y), model.contains(&(x, y)));
                    assert_eq!(lower.contains(&x), model.contains(&(x, y)));
                }
            }
        }
    }

    #[test]
    fn cycle_reaches_the_join_bound_without_reflexive_work() {
        let nodes = [Any, Atom(Int), Atom(Bool)];
        let mut graph = Closure::new(&nodes, &[(0, 1)]);
        assert!(graph.extend(&nodes, &[(1, 2)]));
        assert!(graph.extend(&nodes, &[(2, 0)]));
        assert_eq!(graph.seen.len(), 6);
        assert_eq!(graph.trials, 3 + 6 * 2);
        assert!(!graph.extend(&nodes, &[(0, 0), (2, 1)]));
        assert_eq!(graph.trials, 17);
    }
}
