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

#[derive(Deserialize)]
struct Search {
    client: Client,
    exports: Exports,
    prediction: Prediction,
    queries: Vec<(Vec<Entry>, bool)>,
    checks: Vec<(Vec<Entry>, Option<Scalar>)>,
}

impl Search {
    fn cross_check(&self) {
        for (route, expected) in &self.queries {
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
        let singleton = |s| infer::solve(&self.exports, &[s]).is_some();
        assert_eq!(
            predict::predict(&self.client.body, singleton),
            self.prediction
        );
    }
}

#[derive(Deserialize)]
struct Assembly {
    drafts: Vec<(u64, Draft)>,
    plan: Vec<Pick>,
}

#[derive(Deserialize)]
enum Sample {
    Emit {
        assembly: Assembly,
        search: Search,
        output: Scalar,
        image: Image,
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
    for line in io::stdin().lock().lines() {
        let (assembly, search, output, image, cases, runs) = match serde_json::from_str(&line?)? {
            Sample::Reject(search) => {
                search.cross_check();
                assert!(
                    search.client.infer(&search.exports).is_none(),
                    "unexpected acceptance"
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
        search.cross_check();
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
                executable.run(depth),
                expected,
                "client {images} at depth {depth}"
            );
            clients += 1;
        }
        for (entry, depth, input, expected) in cases {
            assert_eq!(
                executable.program().run(entry, input.clone(), depth),
                expected,
                "image {images}, entry {entry}, input {input:?}, depth {depth}"
            );
            comparisons += 1;
        }
    }
    if images == 0 || rejected == 0 {
        return Err("expected both accepted and rejected samples".into());
    }
    println!(
        "{images} images, {rejected} rejections, {clients} client and {comparisons} entry comparisons passed"
    );
    Ok(())
}
