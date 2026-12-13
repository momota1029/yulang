//! Compare jointly inferred calls with RunInstances.lean.
use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude, cases::Site},
    interval::{Problem, Term},
    mono::Image,
};

#[derive(Deserialize)]
struct Case {
    source: String,
    sites: Vec<[u64; 3]>,
    bounds: Vec<(Term, Term)>,
    expected: Option<Vec<Option<Image>>>,
}

pub(super) fn check() -> Result<(), String> {
    let mut counts = [0usize; 5];
    let lib = Prelude::standard().unwrap();
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let f = lib.case_function(case.source.into()).unwrap();
        let sites: Vec<_> = case
            .sites
            .into_iter()
            .map(|[param, arg, target]| Site {
                params: vec![param],
                args: vec![arg],
                target,
            })
            .collect();
        let problem = Problem {
            inequalities: case.bounds,
            invariant: vec![],
        };
        let (batch, expected) = match (f.infer(&sites, problem), case.expected) {
            (Ok(batch), Some(expected)) => {
                counts[0] += 1;
                (batch, expected)
            }
            (Err(e), None) if e.cause == Cause::InconsistentTypes => {
                counts[1] += 1;
                continue;
            }
            (Err(e), _) => panic!("unexpected diagnostic {e:?} at {i}"),
            _ => panic!("unexpected acceptance at {i}"),
        };
        assert_eq!(batch.routes.len(), sites.len());
        assert_eq!(expected.len(), sites.len());
        // Both inputs of choose occur as separate return entries, so its
        // code identifies the entire input representation in this fixture.
        let mut distinct = Vec::new();
        for (j, (&route, image)) in batch.routes.iter().zip(&expected).enumerate() {
            let code = route.map(|k| &batch.images[k].code);
            assert_eq!(code, image.as_ref(), "batch {i} site {j}");
            match image {
                None => counts[2] += 1,
                Some(v) if distinct.contains(&v) => counts[3] += 1,
                Some(v) => {
                    distinct.push(v);
                    counts[4] += 1;
                }
            }
        }
        assert_eq!(batch.images.len(), distinct.len(), "batch {i}");
    }
    assert!(counts.iter().all(|n| *n > 0));
    let [accepted, rejected, deferred, shared, emitted] = counts;
    println!(
        "inferred enum calls: {accepted} batches, {rejected} rejections, {deferred} deferred calls, {shared} reused images, {emitted} emitted images matched Lean"
    );
    Ok(())
}
