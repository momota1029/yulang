//! Compare structural acceptance and every input hole with Fresh.Interval.Rigid.

use std::collections::BTreeSet;
use std::io::{self, BufRead};
use yu_core::interval::{Problem, Term, TypeRef, View};

// None denotes rejection. A closed, solvable problem has Some([]).
type Witness = Vec<(u64, Term)>;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut accepted = 0;
    let mut rejected = 0;
    let mut checked = 0;
    for line in io::stdin().lock().lines() {
        let (problem, expected): (Problem, Option<Witness>) = serde_json::from_str(&line?)?;
        assert_eq!(problem.is_satisfiable(), expected.is_some(), "{problem:?}");
        let actual = problem.solve();
        let deferred = problem.prepare();
        assert_eq!(actual.is_some(), expected.is_some(), "{problem:?}");
        assert_eq!(deferred.is_some(), expected.is_some(), "{problem:?}");
        if let (Some(solution), Some(values)) = (actual, expected) {
            let deferred = deferred.unwrap();
            accepted += 1;
            let mut holes = BTreeSet::new();
            for (a, b) in &problem.inequalities {
                collect(a, &mut holes);
                collect(b, &mut holes);
            }
            for (i, ty) in values {
                assert!(
                    holes.remove(&i),
                    "unexpected or repeated hole {i} in {problem:?}"
                );
                let value = solution.get(i);
                assert!(
                    agrees(deferred.get(i), &ty),
                    "deferred hole {i} of {problem:?} disagrees with {ty:?}"
                );
                assert!(
                    agrees(value, &ty),
                    "hole {i} of {problem:?}: expected {ty:?}, got {value:?}"
                );
                checked += 1;
            }
            assert!(holes.is_empty(), "missing holes {holes:?} in {problem:?}");
        } else {
            rejected += 1;
        }
    }
    if accepted == 0 || rejected == 0 || checked == 0 {
        return Err("expected accepted and rejected systems and at least one witness".into());
    }
    println!(
        "intervals matched Lean on {accepted} accepted and {rejected} rejected systems, {checked} hole assignments"
    );
    Ok(())
}

fn collect(t: &Term, holes: &mut BTreeSet<u64>) {
    match t {
        Term::Hole(i) => {
            holes.insert(*i);
        }
        Term::Arr(a, b) => {
            collect(a, holes);
            collect(b, holes);
        }
        Term::Field(_, a) => collect(a, holes),
        Term::Any | Term::Atom(_) => {}
    }
}

fn agrees(actual: TypeRef<'_>, expected: &Term) -> bool {
    match (actual.view(), expected) {
        (View::Any, Term::Any) => true,
        (View::Atom(a), Term::Atom(b)) => a == *b,
        (View::Field(k, x), Term::Field(l, y)) => k == l && agrees(x, y),
        (View::Arr(a, b), Term::Arr(x, y)) => agrees(a, x) && agrees(b, y),
        _ => false,
    }
}
