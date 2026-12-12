//! Compare acceptance of each structural problem with Fresh.Interval.Rigid.

use std::io::{self, BufRead};
use yu_core::interval::Problem;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut accepted = 0;
    let mut rejected = 0;
    for line in io::stdin().lock().lines() {
        let (problem, expected): (Problem, bool) = serde_json::from_str(&line?)?;
        let actual = problem.solve().is_some();
        assert_eq!(actual, expected, "{problem:?}");
        if actual {
            accepted += 1;
        } else {
            rejected += 1;
        }
    }
    if accepted == 0 || rejected == 0 {
        return Err("expected both accepted and rejected systems".into());
    }
    println!("intervals matched Lean on {accepted} accepted and {rejected} rejected systems");
    Ok(())
}
