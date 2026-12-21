//! Comparison against the standard Script is restricted to the harness.
use super::{
    Code, Mode, Stats,
    source::{compare, execute, original},
};
use std::io::Write;

pub fn run(path: &std::path::Path) -> Result<(), String> {
    use yu_core::effect::nominal::syntax::{Prelude, script::cps::Error};
    let fail = |e| format!("{} {e}", path.display());
    let text = std::fs::read_to_string(path).map_err(fail)?;
    let lib = Prelude::standard().map_err(|e| format!("{e:?}"))?;
    let (script, input) = lib
        .compile_cps_input_at(text.into(), Some(path))
        .map_err(|e| {
            let (stage, d) = match e {
                Error::Script(d) => ("Script", d),
                Error::OutsideSubset(d) => ("outside CPS subset", d),
            };
            format!(
                "{} bytes {:?} ({stage}) {:?}",
                path.display(),
                d.range,
                d.cause
            )
        })?;
    let output = compare(&script, &input)?;
    std::io::stdout().write_all(&output).map_err(fail)
}

pub fn bench() -> Result<(), String> {
    use std::{hint::black_box, time::Instant};
    use yu_core::effect::nominal::syntax::Prelude;
    const BATCH: usize = 2_000;
    const SAMPLES: usize = 5;
    let lib = Prelude::standard().map_err(|e| format!("{e:?}"))?;
    for (name, text, expected) in [
        ("escape", include_str!("examples/escape.yu"), "701\n802\n"),
        ("multishot", include_str!("examples/multishot.yu"), "27\n"),
        ("protected", include_str!("examples/protected.yu"), "501\n"),
        ("forward", include_str!("examples/forward.yu"), "501\n"),
        ("reentry", include_str!("examples/reentry.yu"), "10050\n"),
        ("payload", include_str!("examples/payload.yu"), "12\n"),
    ] {
        let (script, input) = lib
            .compile_cps_input(text.into())
            .map_err(|e| format!("{e:?}"))?;
        let code = Code::from_input(&input, true);
        let mut samples = [[0.0; SAMPLES]; 2];
        println!("{name} cells={} batch={BATCH}", code.source.len());
        for round in 0..=SAMPLES {
            for i in [round % 2, 1 - round % 2] {
                let start = Instant::now();
                for _ in 0..BATCH {
                    let output = if i == 0 {
                        original(black_box(&script))?
                    } else {
                        let mut stats = Stats::default();
                        let output = execute(black_box(&code), &input, Mode::Adaptive, &mut stats)?;
                        black_box(stats);
                        output
                    };
                    assert_eq!(black_box(output), expected.as_bytes());
                }
                let ns = start.elapsed().as_secs_f64() * 1e9 / BATCH as f64;
                if round > 0 {
                    samples[i][round - 1] = ns;
                }
            }
        }
        for (label, mut times) in ["script", "adaptive"].into_iter().zip(samples) {
            times.sort_unstable_by(f64::total_cmp);
            let (lo, mid, hi) = (times[0], times[SAMPLES / 2], times[SAMPLES - 1]);
            println!("  {label} {mid:.1} [{lo:.1}, {hi:.1}] ns");
        }
    }
    Ok(())
}
