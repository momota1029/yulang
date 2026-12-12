//! Read one JSON object per line from lean/RunMono.lean. Link each
//! generated image once and compare every run with the source evaluator.

use std::io::{self, BufRead};

use serde::Deserialize;
use yu_core::mono::assemble::{Draft, Pick, assemble};
use yu_core::mono::{Entry, Image, Outcome, Value, search};

#[derive(Deserialize)]
struct SolverAnswers {
    calls: Vec<u64>,
    prefixes: Vec<Vec<Entry>>,
    solutions: Vec<Vec<Entry>>,
}

#[derive(Deserialize)]
struct Assembly {
    drafts: Vec<(u64, Draft)>,
    plan: Vec<Pick>,
}

#[derive(Deserialize)]
struct Sample {
    assembly: Assembly,
    search: SolverAnswers,
    image: Image,
    cases: Vec<(usize, usize, Value, Outcome)>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut comparisons = 0;
    let mut images = 0;
    for line in io::stdin().lock().lines() {
        let Sample {
            assembly,
            search,
            image,
            cases,
        } = serde_json::from_str(&line?)?;
        images += 1;
        let (entries, ()) = search::first(
            &search.calls,
            |r| search.prefixes.iter().any(|p| r == p),
            |r| search.solutions.iter().any(|s| r == s).then_some(()),
        )
        .ok_or_else(|| format!("rejected image {images}"))?;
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
    if images == 0 {
        return Err("no images supplied".into());
    }
    println!("{images} images, {comparisons} source comparisons passed");
    Ok(())
}
