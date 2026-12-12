//! Read one JSON object per line from lean/RunMono.lean. Link each
//! generated image once and compare every run with the source evaluator.

use std::io::{self, BufRead};

use serde::Deserialize;
use yu_core::interval::exports::Exports;
use yu_core::mono::assemble::{Draft, Pick, assemble};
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
    fn select(&self) -> Option<(Vec<Entry>, Scalar)> {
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
        self.client
            .infer(&self.exports)
            .map(|(entries, output, _)| (entries, output))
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
    },
    Reject(Search),
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut comparisons = 0;
    let mut images = 0;
    let mut rejected = 0;
    for line in io::stdin().lock().lines() {
        let (assembly, search, output, image, cases) = match serde_json::from_str(&line?)? {
            Sample::Reject(search) => {
                assert!(search.select().is_none(), "unexpected acceptance");
                rejected += 1;
                continue;
            }
            Sample::Emit {
                assembly,
                search,
                output,
                image,
                cases,
            } => (assembly, search, output, image, cases),
        };
        images += 1;
        let (entries, result) = search
            .select()
            .ok_or_else(|| format!("rejected image {images}"))?;
        assert_eq!(result, output, "inferred output for image {images}");
        let output = assemble(assembly.drafts, assembly.plan, entries)
            .map_err(|error| format!("assembly {images}: {error:?}"))?;
        assert_eq!(output, image, "assembly differs for image {images}");
        let program = output
            .link()
            .map_err(|error| format!("image {images}: {error:?}"))?;
        if cases.is_empty() {
            return Err(format!("no tests for image {images}").into());
        }
        for (entry, depth, input, expected) in cases {
            assert_eq!(
                program.run(entry, input.clone(), depth),
                expected,
                "image {images}, entry {entry}, input {input:?}, depth {depth}"
            );
            comparisons += 1;
        }
    }
    if images == 0 || rejected == 0 {
        return Err("expected both accepted and rejected samples".into());
    }
    println!("{images} images, {rejected} rejections, {comparisons} source comparisons passed");
    Ok(())
}
