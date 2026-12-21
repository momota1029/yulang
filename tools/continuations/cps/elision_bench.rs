//! Same source and same backend. Only the boundary analysis changes.
use super::{Code, Mode, Stats, source};
use std::{hint::black_box, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

pub fn run() -> Result<(), String> {
    const BATCH: usize = 5000;
    const BUILDS: usize = 1000;
    const SAMPLES: usize = 5;
    let lib = Prelude::standard().map_err(|e| format!("{e:?}"))?;
    for (name, text) in [
        ("escape", include_str!("examples/escape.yu")),
        ("forward", include_str!("examples/forward.yu")),
        ("disjoint", include_str!("examples/disjoint.yu")),
        ("repeated", include_str!("examples/repeated.yu")),
        ("protected", include_str!("examples/protected.yu")),
        ("reentry", include_str!("examples/reentry.yu")),
    ] {
        let (script, input) = lib
            .compile_cps_input(text.into())
            .map_err(|e| format!("{e:?}"))?;
        let expected = source::original(&script)?;
        let code = [Code::guarded(&input, true), Code::from_input(&input, true)];
        let mut times = [[0.0; SAMPLES]; 2];
        let mut builds = [[0.0; SAMPLES]; 2];
        println!(
            "{name} cells={} batch={BATCH} builds={BUILDS}",
            code[0].source.len()
        );
        for round in 0..=SAMPLES {
            for i in [round % 2, 1 - round % 2] {
                let start = Instant::now();
                for _ in 0..BUILDS {
                    let program = if i == 0 {
                        Code::guarded(black_box(&input), true)
                    } else {
                        Code::from_input(black_box(&input), true)
                    };
                    drop(black_box(program));
                }
                if round > 0 {
                    builds[i][round - 1] = start.elapsed().as_secs_f64() * 1e9 / BUILDS as f64;
                }
                let mut last = Stats::default();
                let start = Instant::now();
                for _ in 0..BATCH {
                    let mut stats = Stats::default();
                    let out =
                        source::execute(black_box(&code[i]), &input, Mode::Adaptive, &mut stats)?;
                    assert_eq!(black_box(out), expected);
                    last = black_box(stats);
                }
                let ns = start.elapsed().as_secs_f64() * 1e9 / BATCH as f64;
                if round > 0 {
                    times[i][round - 1] = ns;
                } else {
                    println!(
                        "  {} activations={} crossings={} elided={} probes={}",
                        ["guarded", "planned"][i],
                        last.activations,
                        last.crossings,
                        last.elided,
                        last.probes
                    );
                }
            }
        }
        for (step, series) in [("lower", builds), ("run", times)] {
            for (name, mut values) in ["guarded", "planned"].into_iter().zip(series) {
                values.sort_unstable_by(f64::total_cmp);
                let (low, mid, high) = (values[0], values[SAMPLES / 2], values[SAMPLES - 1]);
                println!("  {step} {name} {mid:.1} [{low:.1}, {high:.1}] ns");
            }
        }
    }
    Ok(())
}
