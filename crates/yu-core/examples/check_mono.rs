//! Read one JSON object per line from lean/RunMono.lean. Link each
//! generated image once and compare every run with the source evaluator.

use std::io::{self, BufRead};

use serde::Deserialize;
use yu_core::interval::exports::Exports;
use yu_core::mono::assemble::{Draft, Pick};
use yu_core::mono::client::Client;
use yu_core::mono::infer;
use yu_core::mono::predict::{self, Prediction};
use yu_core::mono::{Entry, Image, Outcome, Scalar, Value};
use yu_core::recursive::{Definitions, Resolved};

#[derive(Deserialize)]
struct Search {
    definitions: Definitions,
    client: Client,
    exports: Exports,
    prediction: Prediction,
    queries: Vec<(Vec<Entry>, bool)>,
    checks: Vec<(Vec<Entry>, Option<Scalar>)>,
}

impl Search {
    fn cross_check(&self) -> Resolved {
        let group = self.definitions.resolve().expect("valid recursive group");
        for (route, expected) in &self.queries {
            assert_eq!(
                infer::available(&self.exports, route),
                *expected,
                "joint feasibility {route:?}"
            );
            assert_eq!(
                group.solve(route).is_some(),
                *expected,
                "source query {route:?}"
            );
            assert_eq!(
                infer::solve(&self.exports, route).is_some(),
                *expected,
                "export query {route:?}"
            );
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
        image: serde_json::Value,
        cases: Vec<(usize, usize, Value, Outcome)>,
        runs: Vec<(usize, Outcome)>,
    },
    Reject(Search),
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut comparisons = 0;
    let mut clients = 0;
    let mut images = 0;
    let mut rejected = 0;
    let mut invalid = 0;
    for line in io::stdin().lock().lines() {
        let (assembly, search, output, image, cases, runs) = match serde_json::from_str(&line?)? {
            Sample::Invalid(definitions) => {
                assert!(definitions.resolve().is_err(), "unexpected resolution");
                invalid += 1;
                continue;
            }
            Sample::Reject(search) => {
                let group = search.cross_check();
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
                image,
                cases,
                runs,
            } => (assembly, search, output, image, cases, runs),
        };
        images += 1;
        let group = search.cross_check();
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
        assert_eq!(source.output, output, "source type {images}");
        assert_eq!(
            serde_json::to_value(source.image())?,
            image,
            "encoded image {images}"
        );
        let image: Image = serde_json::from_value(image)?;
        assert_eq!(source.image(), &image, "source image {images}");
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
        let executable = compiled
            .link()
            .map_err(|error| format!("image {images}: {error:?}"))?;
        if cases.is_empty() || runs.is_empty() {
            return Err(format!("no tests for image {images}").into());
        }
        for (depth, expected) in runs {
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
    if images == 0 || rejected == 0 || invalid == 0 {
        return Err("expected both accepted and rejected samples".into());
    }
    println!(
        "{images} images, {rejected} client and {invalid} group rejections, {clients} client and {comparisons} entry comparisons passed"
    );
    Ok(())
}
