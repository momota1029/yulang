//! Current call graph. Iterative Kosaraju in dependency-first order.
//! An unfinished dot blocks its component and all reverse dependents.

pub(crate) struct Components {
    pub(crate) index: Vec<usize>,
    pub(crate) members: Vec<Vec<usize>>,
    pub(crate) safe: Vec<bool>,
}

pub(crate) fn transpose(edges: &[Vec<usize>]) -> (Vec<usize>, Vec<usize>) {
    let n = edges.len();
    // Count into end offsets, then fill backwards. Each cursor ends
    // at its row start and the predecessor order stays source-stable.
    let mut offsets = vec![0usize; n + 1];
    for &dst in edges.iter().flatten() {
        offsets[dst] += 1;
    }
    for i in 1..=n {
        offsets[i] += offsets[i - 1];
    }
    let mut rev = vec![0; offsets[n]];
    for (i, row) in edges.iter().enumerate().rev() {
        for &dst in row {
            offsets[dst] -= 1;
            rev[offsets[dst]] = i;
        }
    }

    (offsets, rev)
}

pub(crate) fn partition(edges: &[Vec<usize>], pending: impl Iterator<Item = usize>) -> Components {
    let n = edges.len();
    let (offsets, rev) = transpose(edges);
    // Finish times in the transpose put dependencies first in pass two.
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    let mut dfs = Vec::new();
    for i in 0..n {
        if seen[i] {
            continue;
        }
        seen[i] = true;
        dfs.push((i, offsets[i]));
        while let Some((v, next)) = dfs.last_mut() {
            if *next < offsets[*v + 1] {
                let w = rev[*next];
                *next += 1;
                if !seen[w] {
                    seen[w] = true;
                    dfs.push((w, offsets[w]));
                }
            } else {
                order.push(*v);
                dfs.pop();
            }
        }
    }

    let mut index = vec![usize::MAX; n];
    let mut members = Vec::new();
    let mut stack = Vec::new();
    for &v in order.iter().rev() {
        if index[v] != usize::MAX {
            continue;
        }
        let id = members.len();
        let mut component = Vec::new();
        index[v] = id;
        stack.push(v);
        while let Some(w) = stack.pop() {
            component.push(w);
            for &dst in &edges[w] {
                if index[dst] == usize::MAX {
                    index[dst] = id;
                    stack.push(dst);
                }
            }
        }
        members.push(component);
    }

    let mut safe = vec![true; members.len()];
    let mut pending = pending.peekable();
    if pending.peek().is_none() {
        return Components {
            index,
            members,
            safe,
        };
    }
    for v in pending {
        safe[index[v]] = false;
    }
    for (id, group) in members.iter().enumerate() {
        for &v in group {
            for &w in &edges[v] {
                debug_assert!(index[w] <= id);
                if !safe[index[w]] {
                    safe[id] = false;
                }
            }
        }
    }
    Components {
        index,
        members,
        safe,
    }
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
