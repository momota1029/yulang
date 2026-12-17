//! Measure projection including partitioning. Input generation, copying and
//! comparison are outside the timer. Use the current partitioner on both sides.
#![allow(dead_code)]

mod graph;
mod recursive {
    pub(crate) use super::graph;
}
mod sweep;

use graph::partition;
use std::{hint::black_box, time::Instant};
type Id = usize;
type Apply = fn(&mut [Vec<Id>], &[bool]) -> Vec<Id>;
include!("before.rs");

fn check(g: &[Vec<Id>], mask: &[bool]) {
    let (mut old, mut new) = (g.to_vec(), g.to_vec());
    assert_eq!(collapse(&mut old, mask), sweep::collapse(&mut new, mask));
    assert_eq!(old, new);
}

fn measure(graph: &[Vec<Id>], mask: &[bool], apply: Apply) -> u128 {
    let mut runs = Vec::new();
    for _ in 0..16 {
        let mut edges = graph.to_vec();
        let start = Instant::now();
        let roots = apply(black_box(&mut edges), black_box(mask));
        black_box((&edges, &roots));
        runs.push(start.elapsed().as_nanos());
    }
    runs.into_iter().sum::<u128>() / 16
}

fn test(name: &str, g: Vec<Vec<Id>>, mask: Vec<bool>) {
    check(&g, &mask);
    let mut results = [vec![], vec![]];
    let apply = [collapse as Apply, sweep::collapse];
    for round in 0..4 {
        for i in [round % 2, 1 - round % 2] {
            let ns = measure(&g, &mask, apply[i]);
            if round != 0 {
                results[i].push(ns);
            }
        }
    }
    for xs in &mut results {
        xs.sort_unstable();
    }
    println!(
        "{name} V={} E={} old={:?} new={:?} ns",
        g.len(),
        g.iter().map(Vec::len).sum::<usize>(),
        results[0],
        results[1]
    );
}

fn main() {
    for bits in 0..512 {
        let rows: Vec<Vec<_>> = (0..3)
            .map(|i| (0..3).filter(|j| bits & (1 << (3 * i + j)) != 0).collect())
            .collect();
        for mask in 0..8 {
            let seeds: Vec<_> = (0..3).map(|i| mask & (1 << i) != 0).collect();
            check(&rows, &seeds);
        }
    }
    let n: usize = 4096;
    let one = (0..n).map(|i| i == 0).collect::<Vec<_>>();
    test(
        "chain",
        (0..n).map(|i| vec![i.saturating_sub(1)]).collect(),
        one.clone(),
    );
    test("cycle", (0..n).map(|i| vec![(i + 1) % n]).collect(), one);
    test(
        "fork",
        (0..n).map(|i| vec![i / 2, i / 3, i / 5]).collect(),
        vec![true; n],
    );
    let width = n / 2;
    let mut wide = vec![vec![]; n];
    for row in &mut wide[width..] {
        row.extend((0..128).map(|j| (j * 911) % width));
    }
    test("fanout", wide.clone(), vec![true; n]);
    for row in &mut wide[width..].iter_mut().step_by(32) {
        row.truncate(4);
    }
    test("mixed", wide, vec![true; n]);
}
