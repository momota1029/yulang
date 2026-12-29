//! Shared integer costs for TeX paragraph and page composition.

/// TeX's integer approximation (tex.web, "badness"). Rounding 100*r³
/// directly also changes ties, which can move a paragraph to another page.
pub(super) fn badness(ratio: f64) -> f64 {
    let r = (297. * ratio.abs()).floor();
    (r * r * r / 262_144.).round().min(10_000.)
}

// Infinitely bad pages tie even if their break penalties differ.
// A page overfull after all allowed shrink is not a candidate.
pub(super) fn page_cost(used: u64, target: u64, stretch: u64, shrink: u64, penalty: i32) -> i32 {
    if used > target.saturating_add(shrink) {
        return i32::MAX;
    }
    let flexibility = if used > target { shrink } else { stretch };
    let ratio = used.abs_diff(target) as f64 / flexibility.max(1) as f64;
    let badness = badness(ratio) as i32;
    if badness == 10000 {
        100000
    } else {
        badness + penalty
    }
}

#[test]
fn integer_page_cost_respects_shrink_and_penalties_at_the_break() {
    assert_eq!(page_cost(98, 100, 2, 1, -300), -200);
    assert_eq!(page_cost(80, 100, 1, 0, -300), 100_000);
    assert_eq!(page_cost(101, 100, 2, 1, 0), 100);
    assert_eq!(page_cost(102, 100, 2, 1, -300), i32::MAX);
}
