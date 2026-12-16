//! Enumerate all page partitions independently of the suffix optimizer.
use std::{cmp::Reverse, num::NonZeroU32};
use yu_core::pagination::{Layout, Limit, paginate};

fn solve(cap: u32, paragraphs: &[u32]) -> Option<Layout> {
    let input: Vec<_> = paragraphs
        .iter()
        .map(|&n| NonZeroU32::new(n).unwrap())
        .collect();
    paginate(NonZeroU32::new(cap).unwrap(), &input, usize::MAX).unwrap()
}

// A bit after each line determines every possible composition of total.
fn partitions(total: u32) -> impl Iterator<Item = Vec<u32>> {
    (0..1u32 << total.saturating_sub(1)).map(move |mask| {
        let mut last = 0;
        let mut out = Vec::new();
        for i in 1..=total {
            if i == total || mask & (1 << (i - 1)) != 0 {
                out.push(i - last);
                last = i;
            }
        }
        out
    })
}

// Count the lines of each paragraph on each page, including whole
// one-line paragraphs. No page-boundary flags or path search are used.
fn legal(paragraphs: &[u32], pages: &[u32]) -> bool {
    let mut first = 0;
    for &size in paragraphs {
        let mut top = 0;
        for &height in pages {
            let overlap = (first + size)
                .min(top + height)
                .saturating_sub(first.max(top));
            if overlap == 1 && size != 1 {
                return false;
            }
            top += height;
        }
        first += size;
    }
    true
}

fn cost(cap: u32, pages: &[u32]) -> u128 {
    pages.iter().map(|&n| u128::from(cap - n).pow(2)).sum()
}

#[test]
fn thirteen_lines_have_six_legal_three_page_layouts() {
    let paragraphs = [3, 4, 6];
    let mut all: Vec<_> = partitions(13)
        .filter(|p| p.len() <= 3 && p.iter().all(|&n| n <= 6) && legal(&paragraphs, p))
        .map(|p| (cost(6, &p), p))
        .collect();
    all.sort();
    assert_eq!(
        all,
        [
            (9, vec![5, 4, 4]),
            (11, vec![5, 5, 3]),
            (13, vec![3, 4, 6]),
            (13, vec![3, 6, 4]),
            (17, vec![5, 2, 6]),
            (17, vec![5, 6, 2]),
        ]
    );
    assert_eq!(
        solve(6, &paragraphs),
        Some(Layout {
            lines: vec![5, 4, 4],
            squared_slack: 9
        })
    );
}

#[test]
fn no_solution_is_distinct_from_resource_exhaustion_and_empty_input() {
    assert_eq!(solve(2, &[3]), None);
    assert_eq!(solve(2, &[5]), None); // A one-line middle fragment is illegal.
    assert_eq!(solve(1, &[1, 1]).unwrap().lines, [1, 1]);
    assert_eq!(
        solve(6, &[]),
        Some(Layout {
            lines: vec![],
            squared_slack: 0
        })
    );
    assert_eq!(
        paginate(NonZeroU32::MIN, &[NonZeroU32::MAX], 100),
        Err(Limit::Lines)
    );
    assert_eq!(
        solve(u32::MAX, &[1]).unwrap().squared_slack,
        u128::from(u32::MAX - 1).pow(2)
    );
}

#[test]
fn ties_are_decided_at_the_first_differing_page() {
    assert_eq!(solve(4, &[5]).unwrap().lines, [3, 2]);
    assert_eq!(solve(4, &[4, 5]).unwrap().lines, [4, 3, 2]);
}

#[test]
fn every_paragraph_partition_against_every_page_partition() {
    for n in 0..=10 {
        let all: Vec<_> = partitions(n).collect();
        for ps in &all {
            let feasible: Vec<_> = all.iter().filter(|pages| legal(ps, pages)).collect();
            for cap in 1..=n + 1 {
                let expected = feasible
                    .iter()
                    .copied()
                    .filter(|pages| pages.iter().all(|&height| height <= cap))
                    .min_by_key(|&pages| (pages.len(), cost(cap, pages), Reverse(pages)))
                    .map(|pages| Layout {
                        lines: pages.clone(),
                        squared_slack: cost(cap, pages),
                    });
                assert_eq!(
                    solve(cap, ps),
                    expected,
                    "capacity {cap}, paragraphs {ps:?}"
                );
            }
        }
    }
}

#[test]
fn a_long_paragraph_needs_no_recursive_search_or_reconstruction() {
    let layout = solve(40, &[100_000]).unwrap();
    assert_eq!(layout.lines, vec![40; 2500]);
    assert_eq!(layout.squared_slack, 0);
}
