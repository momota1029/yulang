//! Syntax-independent constraints shared by open schemes and closed
//! instances. See §§2 and 4 of the unified inference design.
mod signed;
pub use signed::Mark;
#[cfg(feature = "syntax")]
mod values;
#[cfg(feature = "syntax")]
pub(crate) use values::{Instantiation, ValuePrefix};

/// Close one direction of a finite-height system of inclusions.
/// A lower bound advances along ≤ with join. An upper bound advances
/// against ≤ with meet. The initial worklist contains every changed
/// seed, including endpoints of newly connected edges. Revisit only
/// strict changes. Self edges and cycles require no special treatment.
///
/// The same variable can have several representations at once. The
/// selectors keep the SCC's storage and its projection IDs stable.
pub(crate) fn propagate<G: ?Sized, B: Copy + Eq>(
    graph: &mut G,
    work: &mut Vec<usize>,
    adjacent: impl Fn(&G, usize) -> &[usize],
    bound: impl Fn(&mut G, usize) -> &mut B,
    merge: impl Fn(B, B) -> B,
) {
    while let Some(i) = work.pop() {
        let incoming = *bound(graph, i);
        for n in 0..adjacent(graph, i).len() {
            let j = adjacent(graph, i)[n];
            let current = bound(graph, j);
            let next = merge(*current, incoming);
            if next != *current {
                *current = next;
                work.push(j);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closure_follows_reachability_in_either_order_and_with_multiple_bounds() {
        // Independent oracle for every directed graph on three variables.
        // Bits denote distinct requirements, including bits beyond u64.
        let seed = [3u128, 1 << 76, (1 << 127) | 1];
        for mask in 0..512 {
            let mut edges = [Vec::new(), Vec::new(), Vec::new()];
            let mut path = [[false; 3]; 3];
            for i in 0..3 {
                path[i][i] = true;
                for (j, reachable) in path[i].iter_mut().enumerate() {
                    if mask & (1 << (3 * i + j)) != 0 {
                        edges[i].push(j);
                        *reachable = true;
                    }
                }
            }
            for k in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        path[i][j] |= path[i][k] && path[k][j];
                    }
                }
            }
            let expected: [u128; 3] =
                std::array::from_fn(|j| (0..3).filter(|&i| path[i][j]).fold(0, |s, i| s | seed[i]));
            for mut work in [vec![0, 1, 2], vec![2, 1, 0]] {
                let mut graph = (&edges, seed);
                propagate(
                    &mut graph,
                    &mut work,
                    |g, i| &g.0[i],
                    |g, i| &mut g.1[i],
                    |a, b| a | b,
                );
                assert_eq!(graph.1, expected);
            }
        }
    }
}
