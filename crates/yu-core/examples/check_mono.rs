//! Read one JSON object per line from lean/RunMono.lean. Link each
//! generated image once and compare every run with the source evaluator.

use std::collections::BTreeSet;
use std::io::{self, BufRead};

use serde::Deserialize;
use yu_core::interval::Solution;
use yu_core::interval::exports::Exports;
use yu_core::mono::assemble::{Draft, Pick};
use yu_core::mono::client::Client;
use yu_core::mono::infer;
use yu_core::mono::predict::{self, Prediction};
use yu_core::mono::{Entry, Image, Outcome, Scalar, Value};
use yu_core::recursive::{Definitions, Resolved};

mod support;

use support::{Witness, agrees};

#[derive(Default)]
struct Counts {
    queries: usize,
    query_types: usize,
    output_types: usize,
}

fn captures(declared: &[u64], expected: &Witness, actual: &Solution) {
    let mut names = declared.iter().copied().collect::<BTreeSet<_>>();
    for (i, ty) in expected {
        assert!(names.remove(i), "unexpected or repeated capture {i}");
        let value = actual.get(*i);
        assert!(
            agrees(value, ty),
            "capture {i}: expected {ty:?}, got {value:?}"
        );
    }
    assert!(names.is_empty(), "missing captures {names:?}");
}

#[derive(Deserialize)]
struct Search {
    definitions: Definitions,
    client: Client,
    exports: Exports,
    prediction: Prediction,
    queries: Vec<(Vec<Entry>, Option<Witness>)>,
    checks: Vec<(Vec<Entry>, Option<Scalar>)>,
}

impl Search {
    fn cross_check(&self, counts: &mut Counts) -> Resolved {
        let group = self.definitions.resolve().expect("valid recursive group");
        for (route, expected) in &self.queries {
            let source = group.solve(route);
            let exported = infer::solve(&self.exports, route);
            let accepted = expected.is_some();
            assert_eq!(
                infer::available(&self.exports, route),
                accepted,
                "joint feasibility {route:?}"
            );
            assert_eq!(source.is_some(), accepted, "source query {route:?}");
            assert_eq!(exported.is_some(), accepted, "export query {route:?}");
            counts.queries += 1;
            if let Some(witness) = expected {
                captures(&self.definitions.captured, witness, &source.unwrap());
                captures(&self.definitions.captured, witness, &exported.unwrap());
                counts.query_types += witness.len();
            }
        }
        for (route, expected) in &self.checks {
            assert_eq!(
                self.client.check(route),
                *expected,
                "client query {route:?}"
            );
        }
        let singleton = |s| infer::available(&self.exports, &[s]);
        assert_eq!(
            predict::predict(&self.client.body, singleton),
            self.prediction
        );
        group
    }
}

#[derive(Deserialize)]
struct Assembly {
    drafts: Vec<(u64, Draft)>,
    plan: Vec<Pick>,
}

#[derive(Deserialize)]
enum Sample {
    Invalid(Definitions),
    Emit {
        assembly: Assembly,
        search: Search,
        output: Scalar,
        witness: Witness,
        image: serde_json::Value,
        cases: Vec<(usize, usize, Value, Outcome)>,
        runs: Vec<(usize, Outcome)>,
    },
    Reject(Search),
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut counts = Counts::default();
    let mut comparisons = 0;
    let mut clients = 0;
    let mut images = 0;
    let mut rejected = 0;
    let mut invalid = 0;
    for line in io::stdin().lock().lines() {
        let (assembly, search, output, witness, image, cases, runs) =
            match serde_json::from_str(&line?)? {
                Sample::Invalid(definitions) => {
                    assert!(definitions.resolve().is_err(), "unexpected resolution");
                    invalid += 1;
                    continue;
                }
                Sample::Reject(search) => {
                    let group = search.cross_check(&mut counts);
                    assert!(
                        search.client.infer(&search.exports).is_none(),
                        "unexpected acceptance"
                    );
                    assert!(
                        group.compile(search.client).is_err(),
                        "accepted source client"
                    );
                    rejected += 1;
                    continue;
                }
                Sample::Emit {
                    assembly,
                    search,
                    output,
                    witness,
                    image,
                    cases,
                    runs,
                } => (assembly, search, output, witness, image, cases, runs),
            };
        images += 1;
        let group = search.cross_check(&mut counts);
        // Local indices for argument types may differ between the two interners.
        let pick = |p: &Pick| {
            (
                p.caller,
                p.dot.producer,
                p.dot.key.clone(),
                p.dot.slot,
                p.target,
            )
        };
        assert!(
            group
                .plan()
                .iter()
                .map(pick)
                .eq(assembly.plan.iter().map(pick))
        );
        let source = group
            .compile(search.client.clone())
            .map_err(|error| format!("source {images}: {error:?}"))?;
        captures(&search.definitions.captured, &witness, &source.witness);
        assert_eq!(source.output, output, "source type {images}");
        assert_eq!(
            serde_json::to_value(source.image())?,
            image,
            "encoded image {images}"
        );
        let image: Image = serde_json::from_value(image)?;
        assert_eq!(source.image(), &image, "source image {images}");
        let batch = search
            .definitions
            .resolve()
            .unwrap()
            .export(image.entries.clone())
            .unwrap();
        assert_eq!(batch.image, image, "batch {images}");
        let direct = source
            .link()
            .map_err(|error| format!("source link {images}: {error:?}"))?;
        let compiled = search
            .client
            .compile(&search.exports, assembly.drafts, assembly.plan)
            .map_err(|error| format!("compilation {images}: {error:?}"))?;
        assert_eq!(
            compiled.output, output,
            "inferred output for image {images}"
        );
        assert_eq!(
            compiled.image(),
            &image,
            "assembly differs for image {images}"
        );
        captures(&search.definitions.captured, &witness, &compiled.witness);
        counts.output_types += witness.len();
        let executable = compiled
            .link()
            .map_err(|error| format!("image {images}: {error:?}"))?;
        if cases.is_empty() || runs.is_empty() {
            return Err(format!("no tests for image {images}").into());
        }
        #[cfg(feature = "jit")]
        let native = direct.jit().map_err(|e| format!("JIT {images}: {e:?}"))?;
        for (depth, expected) in runs {
            #[cfg(feature = "jit")]
            assert_eq!(
                native.run(depth),
                expected,
                "native client {images}, depth {depth}"
            );
            assert_eq!(
                direct.run(depth),
                expected,
                "source {images}, depth {depth}"
            );
            assert_eq!(
                executable.run(depth),
                expected,
                "client {images} at depth {depth}"
            );
            clients += 1;
        }
        for (entry, depth, input, expected) in cases {
            #[cfg(feature = "jit")]
            assert_eq!(
                native.group().run(entry, input.clone(), depth),
                expected,
                "native {images}, entry {entry}, depth {depth}"
            );
            assert_eq!(
                direct.program().run(entry, input.clone(), depth),
                expected,
                "source {images}, entry {entry}, depth {depth}"
            );
            assert_eq!(
                executable.program().run(entry, input.clone(), depth),
                expected,
                "image {images}, entry {entry}, input {input:?}, depth {depth}"
            );
            comparisons += 1;
        }
    }
    #[cfg(feature = "jit")]
    println!("Cranelift matched the source for {clients} clients and {comparisons} entries");
    if images == 0 || rejected == 0 || invalid == 0 {
        return Err("expected both accepted and rejected samples".into());
    }
    if counts.query_types == 0 || counts.output_types == 0 {
        return Err("expected captured types in queries and compiled outputs".into());
    }
    println!(
        "{} queries, {} query and {} output capture assignments matched Lean",
        counts.queries, counts.query_types, counts.output_types
    );
    println!(
        "{images} images, {rejected} client and {invalid} group rejections, {clients} client and {comparisons} entry comparisons passed"
    );
    Ok(())
}
