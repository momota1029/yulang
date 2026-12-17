//! Current call graph. Iterative Kosaraju in dependency-first order.
//! An unfinished dot blocks its component and all reverse dependents.

pub(crate) struct Components {
    pub(crate) index: Vec<usize>,
    pub(crate) members: Vec<Vec<usize>>,
    pub(crate) safe: Vec<bool>,
}

mod collect;
mod finish;
mod publish;
#[cfg(test)]
pub(super) mod replay;
mod transpose;

pub(crate) use transpose::transpose;

pub(crate) fn partition(edges: &[Vec<usize>], pending: impl Iterator<Item = usize>) -> Components {
    let (offsets, rev) = transpose(edges);
    // Finish times in the transpose put dependencies first in pass two.
    let order = finish::finish(&offsets, &rev);

    let (index, members) = collect::collect(edges, &order);
    #[cfg(test)]
    let mut sites = replay::start();
    #[cfg(test)]
    let pending = pending.inspect(|&i| {
        if let Some(xs) = &mut sites {
            xs.push(i);
        }
    });
    let safe = publish::publish(edges, &index, &members, pending);
    let c = Components {
        index,
        members,
        safe,
    };
    #[cfg(test)]
    if let Some(p) = sites {
        replay::snapshot(edges, p, offsets, rev, order, &c);
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partition_and_publication_match_all_three_vertex_graphs() {
        for bits in 0..512 {
            let mut edges = vec![vec![]; 3];
            let mut path = [[false; 3]; 3];
            for i in 0..3 {
                for (j, reachable) in path[i].iter_mut().enumerate() {
                    if bits & (1 << (3 * i + j)) != 0 {
                        edges[i].push(j);
                        *reachable = true;
                    }
                }
                path[i][i] = true;
            }
            for k in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        path[i][j] |= path[i][k] && path[k][j];
                    }
                }
            }
            for pending in 0..8 {
                let sites = || (0..3).filter(|i| pending & (1 << i) != 0);
                let c = partition(&edges, sites());
                for i in 0..3 {
                    assert_eq!(c.safe[c.index[i]], sites().all(|k| !path[i][k]));
                    for j in 0..3 {
                        assert_eq!(c.index[i] == c.index[j], path[i][j] && path[j][i]);
                        if path[i][j] {
                            assert!(c.index[j] <= c.index[i]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn long_cycle_uses_no_recursion() {
        let n = 100_000;
        let edges: Vec<_> = (0..n).map(|i| vec![(i + 1) % n]).collect();
        let c = partition(&edges, std::iter::once(5));
        assert_eq!(c.members.len(), 1);
        assert_eq!(c.safe, [false]);
    }
}
