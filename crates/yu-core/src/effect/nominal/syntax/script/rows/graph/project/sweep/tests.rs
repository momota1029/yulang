use super::*;
use smallvec::smallvec;

// Independent transitive closure. The production sweep must preserve a
// query for every input, including distinct inputs mapped to one root.
fn paths(rows: &[Predecessors]) -> Vec<Vec<bool>> {
    let n = rows.len();
    let mut reach = vec![vec![false; n]; n];
    for (i, xs) in rows.iter().enumerate() {
        reach[i][i] = true;
        for &j in xs {
            reach[i][j] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                reach[i][j] |= reach[i][k] && reach[k][j];
            }
        }
    }
    reach
}

#[test]
fn every_small_projection_preserves_each_seed() {
    for bits in 0..512 {
        let original: Vec<Predecessors> = (0..3)
            .map(|i| (0..3).filter(|j| bits & (1 << (3 * i + j)) != 0).collect())
            .collect();
        let old = paths(&original);
        for mask in 0..8 {
            let inputs: Vec<_> = (0..3).map(|i| mask & (1 << i) != 0).collect();
            let mut rows = original.clone();
            let roots = collapse(&mut rows, &inputs);
            let new = paths(&rows);
            for (i, &r) in roots.iter().enumerate() {
                assert_eq!(roots[r], r);
                assert!(old[i][r]);
                assert!(rows[i].windows(2).all(|w| w[0] < w[1]));
                assert!(i == r || rows[i].is_empty());
                for (j, &s) in roots.iter().enumerate() {
                    if inputs[j] {
                        assert_eq!(old[i][j], new[r][s], "graph {bits}, seed mask {mask}");
                        assert!(old[s][j]);
                    }
                }
            }
        }
    }
}

#[test]
fn empty_cycles_disappear_before_repeated_aliases_are_forwarded() {
    let mut rows = [
        smallvec![1],
        smallvec![0],
        smallvec![3, 3, 0],
        smallvec![4, 1, 4],
        smallvec![1],
        smallvec![6, 3, 6, 0, 2, 4],
        smallvec![],
    ];
    let roots = collapse(&mut rows, &[false, false, false, false, true, false, true]);
    assert_eq!(roots[0], roots[1]);
    assert_eq!(roots[2..], [4, 4, 4, 5, 6]);
    assert_eq!(rows[5].as_slice(), [4, 6]);
    assert_eq!(rows.into_iter().flatten().count(), 2);
}

#[test]
fn wide_unsorted_and_duplicate_edges_have_one_order() {
    let n = 4096;
    let mut rows = vec![Predecessors::new(); n + 1];
    for i in 0..n {
        let j = (i * 3697) % n + 1;
        rows[0].extend([j, j]);
    }
    let roots = collapse(&mut rows, &vec![true; n + 1]);
    assert_eq!(roots, (0..=n).collect::<Vec<_>>());
    assert_eq!(rows[0].as_slice(), (1..=n).collect::<Vec<_>>());
}

#[test]
fn sparse_fallback_and_dense_reuse_agree_across_word_boundaries() {
    let n: usize = 4097;
    let mut scratch = Vec::new();
    let mut small = smallvec![4096, 64, 63, 64, 1];
    assert!(!prepare(n, &mut small, &mut scratch));
    assert!(scratch.is_empty());
    let mut wide: Predecessors = (0..4097).rev().step_by(63).collect();
    let mut mix = vec![Predecessors::new(); n];
    mix[0] = wide.clone();
    mix[2] = small;
    assert!(prepare(n, &mut wide, &mut scratch));
    assert_eq!(scratch, vec![0; 65]);
    let mut repeated = smallvec![4095; 65];
    assert!(prepare(n, &mut repeated, &mut scratch));
    assert_eq!(repeated.as_slice(), [4095]);
    let roots = collapse(&mut mix, &vec![true; n]);
    assert_eq!(roots, (0..n).collect::<Vec<_>>());
    assert_eq!(mix[0], wide);
    assert_eq!(mix[2].as_slice(), [1, 63, 64, 4096]);
}

// SccSources.unreserved and SccSources.reserved. A carrier is not
// initially quantified but may be named later by Boundary::arithmetic.
#[test]
fn reserved_carrier_does_not_flow_back_to_the_input() {
    let mut chain = [smallvec![], smallvec![0]];
    let roots = collapse(&mut chain, &[true, true]);
    assert_eq!(roots, [0, 1]);
    assert_eq!(
        chain.each_ref().map(Predecessors::as_slice),
        [&[][..], &[0]]
    );
    let visible = paths(&chain);
    assert!(visible[roots[1]][roots[0]]);
    assert!(!visible[roots[0]][roots[1]]);
}
