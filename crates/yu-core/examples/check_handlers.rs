//! Read checked programs and interaction trees from lean/RunHandlers.lean.
//! Reuse each Rust request for all branches, including nested requests.

use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::effect::{Instr, Mark, Outcome, Value, infer::Summary};

#[derive(Deserialize)]
struct Sample {
    code: Instr,
    expected: Expected,
}

#[derive(Deserialize)]
struct Expected {
    fuel: usize,
    verdict: Verdict,
}

#[derive(Deserialize)]
enum Verdict {
    Return(Value),
    Request(Mark, bool, Vec<(u64, Expected)>),
}

#[derive(Default)]
struct Counts {
    programs: usize,
    returns: usize,
    requests: usize,
    resumes: usize,
}

fn check<'p>(
    ty: &Summary,
    expected: Expected,
    run: &dyn Fn(usize) -> Outcome<'p>,
    count: &mut Counts,
) {
    let fuel = expected.fuel;
    assert!(matches!(run(fuel - 1), Outcome::Timeout));
    match (expected.verdict, run(fuel)) {
        (Verdict::Return(v), Outcome::Returned(x)) => {
            assert_eq!(x, v);
            assert!(ty.values.contains(&v.point()));
            count.returns += 1;
        }
        (Verdict::Request(o, b, answers), Outcome::Suspended(q)) => {
            assert_eq!(q.mark, &o);
            assert!(ty.row.contains(q.mark));
            assert_eq!(q.payload, b);
            count.requests += 1;
            for (i, expected) in answers {
                count.resumes += 1;
                check(ty, expected, &|n| q.resume(i, n), count);
            }
        }
        (_, found) => panic!(
            "unexpected outcome in program {}: {found:?}",
            count.programs
        ),
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut count = Counts::default();
    for line in io::stdin().lock().lines() {
        let Sample { code, expected } = serde_json::from_str(&line?)?;
        count.programs += 1;
        let ty = code.infer(&|_, _| true).expect("rejected checked handler");
        check(&ty, expected, &|n| code.run(n), &mut count);
    }
    let Counts {
        programs,
        returns,
        requests,
        resumes,
    } = count;
    assert!(programs > 0 && returns > 0 && requests > 0 && resumes > requests);
    println!(
        "{programs} handler programs, {returns} returns, {requests} requests, {resumes} resumes matched Lean"
    );
    Ok(())
}
