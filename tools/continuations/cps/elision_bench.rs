//! Compare adjacent source lowering passes on the same input and runtime.
use super::{
    Code, Mode, Stats,
    lower::Analysis::{self, *},
    source,
};
use std::{hint::black_box, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

pub fn boundaries() -> Result<(), String> {
    run::<5, 2>(
        [Guarded, Boundaries],
        &[
            ("escape", include_str!("examples/escape.yu")),
            ("forward", include_str!("examples/forward.yu")),
            ("disjoint", include_str!("examples/disjoint.yu")),
            ("repeated", include_str!("examples/repeated.yu")),
            ("protected", include_str!("examples/protected.yu")),
            ("reentry", include_str!("examples/reentry.yu")),
        ],
    )
}

pub fn direct() -> Result<(), String> {
    run::<3, 3>(
        [Boundaries, Calls, Packed],
        &[
            ("repeated", include_str!("examples/repeated.yu")),
            ("relay", include_str!("examples/relay.yu")),
            ("mixed", include_str!("examples/mixed.yu")),
            ("protected", include_str!("examples/protected.yu")),
            ("escape", include_str!("examples/escape.yu")),
        ],
    )
}

pub fn known() -> Result<(), String> {
    run::<3, 2>(
        [Packed, Known],
        &[
            ("relay", include_str!("examples/relay.yu")),
            ("variants", include_str!("examples/variants.yu")),
            ("mixed", include_str!("examples/mixed.yu")),
            ("payload", include_str!("examples/payload.yu")),
            ("repeated", include_str!("examples/repeated.yu")),
            ("escape", include_str!("examples/escape.yu")),
        ],
    )
}

pub fn choice() -> Result<(), String> {
    run::<3, 2>(
        [Known, Selected],
        &[
            ("repeated", include_str!("examples/repeated.yu")),
            ("selected", include_str!("examples/selected.yu")),
            ("both", include_str!("examples/both.yu")),
            ("partial", include_str!("examples/partial.yu")),
            ("relay", include_str!("examples/relay.yu")),
            ("escape", include_str!("examples/escape.yu")),
        ],
    )
}

pub fn effectful() -> Result<(), String> {
    run::<5, 2>(
        [Selected, Effectful],
        &[
            ("partial", include_str!("examples/partial.yu")),
            ("mixed", include_str!("examples/mixed.yu")),
            ("rebind", include_str!("examples/rebind.yu")),
            (
                "conditional-send",
                include_str!("examples/conditional-send.yu"),
            ),
            ("selected", include_str!("examples/selected.yu")),
            ("protected", include_str!("examples/protected.yu")),
        ],
    )
}

pub fn multi() -> Result<(), String> {
    run::<5, 3>(
        [Selected, Effectful, Multi],
        &[
            ("multi", include_str!("examples/multi.yu")),
            ("alternating", include_str!("examples/alternating.yu")),
            ("multi-fold", include_str!("examples/multi-fold.yu")),
            ("rebind", include_str!("examples/rebind.yu")),
            ("partial", include_str!("examples/partial.yu")),
            (
                "conditional-send",
                include_str!("examples/conditional-send.yu"),
            ),
            ("selected", include_str!("examples/selected.yu")),
            ("protected", include_str!("examples/protected.yu")),
        ],
    )
}

fn run<const SAMPLES: usize, const N: usize>(
    passes: [Analysis; N],
    cases: &[(&str, &str)],
) -> Result<(), String> {
    const BATCH: usize = 5000;
    const BUILDS: usize = 1000;
    let names = passes.map(|p| match p {
        Guarded => "guarded",
        Boundaries => "elided",
        Calls => "calls",
        Packed => "packed",
        Known => "known",
        Selected => "selected",
        Effectful => "effectful",
        Multi => "multi",
    });
    let with_script = passes.contains(&Packed) || passes.contains(&Selected);
    let lib = Prelude::standard().map_err(|e| format!("{e:?}"))?;
    for &(name, text) in cases {
        let (script, input) = lib
            .compile_cps_input(text.into())
            .map_err(|e| format!("{e:?}"))?;
        let expected = source::original(&script)?;
        let lower = |i| Code::with_analysis(black_box(&input), true, passes[i]);
        let code: [_; N] = std::array::from_fn(lower);
        let mut original = [0.0; SAMPLES];
        let mut times = [[0.0; SAMPLES]; N];
        let mut builds = [[0.0; SAMPLES]; N];
        println!(
            "{name} cells={} batch={BATCH} builds={BUILDS} samples={SAMPLES}",
            code[0].source.len()
        );
        if let Some(i) = passes.iter().position(|p| *p == Known) {
            println!("  known nodes={}", code[i].known.nodes.len());
        }
        for (i, pass) in passes.iter().enumerate() {
            if matches!(pass, Selected | Effectful | Multi) {
                let (tables, rows) = code[i].known.choice_counts();
                println!(
                    "  {} nodes={} tables={tables} rows={rows}",
                    names[i],
                    code[i].known.nodes.len()
                );
            }
        }
        for round in 0..=SAMPLES {
            for j in 0..N {
                let i = (round + j) % N;
                let start = Instant::now();
                for _ in 0..BUILDS {
                    drop(black_box(lower(i)));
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
                        "  {} activations={} crossings={} elided={} probes={} joins={} captures={} resumes={} cps_selections={} effect_entries={} effect_sends={} jumps={} copies={} writes={} reads={} shared_tails={}",
                        names[i],
                        last.activations,
                        last.crossings,
                        last.elided,
                        last.probes,
                        last.joins,
                        last.captures,
                        last.resumes,
                        last.selected,
                        last.effectful,
                        last.effect_sends,
                        last.jumps,
                        last.copied,
                        last.register_writes,
                        last.register_reads,
                        last.shared_tails
                    );
                }
            }
            if with_script {
                let start = Instant::now();
                for _ in 0..BATCH {
                    assert_eq!(black_box(source::original(black_box(&script))?), expected);
                }
                if round > 0 {
                    original[round - 1] = start.elapsed().as_secs_f64() * 1e9 / BATCH as f64;
                }
            }
        }
        for (step, series) in [("lower", builds), ("run", times)] {
            for (name, values) in names.into_iter().zip(series) {
                report(step, name, values);
            }
        }
        if with_script {
            report("run", "script", original);
        }
    }
    Ok(())
}

fn report<const N: usize>(step: &str, name: &str, mut values: [f64; N]) {
    values.sort_unstable_by(f64::total_cmp);
    let (low, mid, high) = (values[0], values[N / 2], values[N - 1]);
    println!("  {step} {name} {mid:.1} [{low:.1}, {high:.1}] ns");
}
