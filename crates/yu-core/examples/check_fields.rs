//! Compare normalized open rows and field applications with Lean.
use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::effect::{
    field::{Bound, Transfer},
    infer::Row,
};

#[derive(Deserialize)]
struct Case {
    accepts: Bound,
    emits: Bound,
    actual: Row,
    rigid: bool,
    projected: Option<Row>,
}

fn main() {
    let mut counts = [0usize; 4];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let t = Transfer::new(case.accepts, case.emits);
        let mut body = Bound::default();
        body.include(t.callback());
        body.mask(&case.actual);
        assert_eq!(t.result().admits(&body), case.rigid, "construction {i}");
        assert_eq!(t.project(case.actual), case.projected, "projection {i}");
        counts[usize::from(case.rigid)] += 1;
        counts[2 + usize::from(case.projected.is_some())] += 1;
    }
    assert!(counts.iter().all(|&n| n > 0));
    println!(
        "field rows: {} constructions, {} projections checked",
        counts[0] + counts[1],
        counts[2] + counts[3]
    );
}
