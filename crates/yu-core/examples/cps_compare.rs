//! Compare two checked executions of the same script in the same process.
//! Pass --compile before SAMPLES to time selection and checks without executing.
//! --dispatch times the ordinary selector and names the backend it picked.
//! --coverage compares checked dispatch across files, including failures.
//! --data measures two fixed scripts with native file I/O. Other programs
//! always use the preview host. Check output on every run and exclude warm-up.
#[path = "../native/allocator.rs"]
mod allocator;

use std::{env, fs, hint::black_box, path::Path, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunTarget, Script, cps::Program},
};

const DEPTH: usize = 65536;

fn original(s: &Script) -> Vec<u8> {
    let mut bytes = Vec::new();
    s.run_with_host(&mut bytes, DEPTH, Host::Preview).unwrap();
    bytes
}

fn registers(p: &Program) -> Vec<u8> {
    let mut bytes = Vec::new();
    p.run_to(&mut bytes, DEPTH).unwrap();
    bytes
}

#[derive(Clone, Copy, Debug)]
enum Route {
    Script,
    Registers,
    Fallback,
}

// Compare the ordinary CLI partitions including selection and late checks.
// A run must keep using the route announced before measuring.
fn entry(lib: &Prelude, text: Arc<str>, file: &Path, route: Route, execute: bool) -> Vec<u8> {
    let mut bytes = Vec::new();
    lib.run_selected(
        text,
        Some(file),
        true,
        !matches!(route, Route::Script),
        |target| match target {
            RunTarget::Registers(p) if matches!(route, Route::Registers) => {
                if execute {
                    p.run_to(&mut bytes, DEPTH)?;
                } else {
                    black_box(p);
                }
                Ok(Vec::new())
            }
            RunTarget::Script(s, None) if !matches!(route, Route::Registers) => {
                if execute {
                    s.run_with_host(&mut bytes, DEPTH, Host::Preview)
                } else {
                    black_box(s);
                    Ok(Vec::new())
                }
            }
            _ => panic!("{} did not use the requested backend", file.display()),
        },
    )
    .unwrap();
    bytes
}

fn measure(reps: usize, run: &mut dyn FnMut() -> Vec<u8>, expected: &[u8]) -> f64 {
    let start = Instant::now();
    for _ in 0..reps {
        assert_eq!(black_box(run()), expected);
    }
    start.elapsed().as_secs_f64() * 1e6 / reps as f64
}

fn paired(
    label: &str,
    samples: usize,
    expected: &[u8],
    mut normal: impl FnMut() -> Vec<u8>,
    mut cps: impl FnMut() -> Vec<u8>,
) {
    // Pick one batch length for both implementations. Stay bounded on
    // both sub-microsecond examples and expensive compiler inputs.
    let a = measure(1, &mut normal, expected);
    let b = measure(1, &mut cps, expected);
    let reps = (20_000.0 / a.max(b)).round().clamp(1., 100_000.) as usize;
    let mut results = [Vec::new(), Vec::new()];
    let jobs: [&mut dyn FnMut() -> Vec<u8>; 2] = [&mut normal, &mut cps];
    for round in 0..samples {
        for i in [round % 2, 1 - round % 2] {
            results[i].push(measure(reps, jobs[i], expected));
        }
    }
    print!(" {label} reps={reps}");
    for xs in &mut results {
        xs.sort_by(f64::total_cmp);
        print!(
            " {:.3}[{:.3},{:.3}]",
            xs[samples / 2],
            xs[0],
            xs[samples - 1]
        );
    }
    println!(" {:.3}x", results[0][samples / 2] / results[1][samples / 2]);
}

fn compare(lib: &Prelude, file: &Path, samples: usize, compile_only: bool) {
    let text: Arc<str> = fs::read_to_string(file).unwrap().into();
    if compile_only {
        // The ordinary entry still validates deferred declarations and
        // must reach the requested backend, even for a file with host IO.
        println!("{} source_bytes={}", file.display(), text.len());
        paired(
            "compile",
            samples,
            &[],
            || entry(lib, text.clone(), file, Route::Script, false),
            || entry(lib, text.clone(), file, Route::Registers, false),
        );
        return;
    }
    let s = lib.compile_at(text.clone(), Some(file), false).unwrap();
    let (checked, p) = lib.compile_cps_at(text.clone(), Some(file)).unwrap();
    let expected = original(&s);
    assert_eq!(original(&checked), expected);
    let (actual, t) = p.observe(DEPTH).unwrap();
    assert_eq!(actual, expected);
    println!(
        "{} bytes={} code={} calls={} primitives={} direct={} expansions={} tails={} returns={} slots={} closures={} suspended={} bypassed={} requests={} indexed={} scanned={} captures={} recycled={} consumed={} saved={} resumes={} restored={} fused={} skipped={} marks={} reuse={} copies={} elements={} fallback={} inplace={} forked={}",
        file.display(),
        expected.len(),
        p.instructions(),
        t.calls,
        t.primitives,
        t.direct,
        t.expansions,
        t.tails,
        t.max_returns,
        t.max_registers,
        t.closures,
        t.delayed_resumes,
        t.forced_resumes,
        t.requests,
        t.indexed,
        t.scanned,
        t.captures,
        t.recycled,
        t.consumed,
        t.saved_registers,
        t.resumes,
        t.restored_registers,
        t.tail_resumes,
        t.skipped_registers,
        t.max_marks,
        t.reused_lists,
        t.copied_items,
        t.batch_elements,
        t.batch_fallbacks,
        t.in_place,
        t.forked
    );
    paired("run", samples, &expected, || original(&s), || registers(&p));
    paired(
        "compile+run",
        samples,
        &expected,
        || entry(lib, text.clone(), file, Route::Script, true),
        || entry(lib, text.clone(), file, Route::Registers, true),
    );
}

// The strict experiment has a smaller import surface. Borrow the two
// ordinary checked programs together for the run-only comparison, then
// release both before measuring selection and transformation.
fn dispatch(lib: &Prelude, file: &Path, samples: usize) {
    let text: Arc<str> = fs::read_to_string(file).unwrap().into();
    let mut chosen = None;
    lib.run_selected(text.clone(), Some(file), true, false, |target| {
        let RunTarget::Script(vm, None) = target else {
            panic!("{}: expected a script", file.display())
        };
        lib.run_selected(text.clone(), Some(file), true, true, |target| {
            let route = match target {
                RunTarget::Registers(_) => Route::Registers,
                RunTarget::Script(_, None) => Route::Fallback,
                _ => panic!("{}: unexpected rendering", file.display()),
            };
            let expected = original(vm);
            println!(
                "{} route={route:?} source_bytes={} output_bytes={}",
                file.display(),
                text.len(),
                expected.len()
            );
            paired(
                "run",
                samples,
                &expected,
                || original(vm),
                || match &target {
                    RunTarget::Registers(p) => registers(p),
                    RunTarget::Script(s, _) => original(s),
                },
            );
            chosen = Some((route, expected));
            Ok(Vec::new())
        })
        .unwrap();
        Ok(Vec::new())
    })
    .unwrap();
    let (route, expected) = chosen.expect("no executable program");
    for (label, execute) in [("compile", false), ("compile+run", true)] {
        paired(
            label,
            samples,
            if execute { &expected } else { &[] },
            || entry(lib, text.clone(), file, Route::Script, execute),
            || entry(lib, text.clone(), file, route, execute),
        );
    }
}

// The only programs executed with native file access are these two
// fixed read-only fixtures. Command line arguments select CSV inputs.
fn data(lib: &Prelude, samples: usize, files: &[String]) {
    let (groups, fit) = match files {
        [] => (&[][..], &[][..]),
        [_, _, _] => files.split_at(1),
        _ => panic!("cps_compare --data SAMPLES [GROUPED TRAIN TEST]"),
    };
    for (file, source, args) in [
        (
            "examples/16_grouped_file.yu",
            include_str!("../../../examples/16_grouped_file.yu"),
            groups,
        ),
        (
            "examples/21_streaming_fit.yu",
            include_str!("../../../examples/21_streaming_fit.yu"),
            fit,
        ),
    ] {
        let text: Arc<str> = source.into();
        let path = Some(Path::new(file));
        lib.run_selected(text.clone(), path, true, false, |target| {
            let RunTarget::Script(vm, None) = target else {
                panic!("{file}: expected a script")
            };
            lib.run_selected(text.clone(), path, true, true, |target| {
                let RunTarget::Registers(program) = target else {
                    panic!("{file}: missing register execution")
                };
                let script = || {
                    let mut out = Vec::new();
                    vm.run_with_args(&mut out, DEPTH, Host::Native, args)
                        .unwrap();
                    out
                };
                let registers = || {
                    let mut out = Vec::new();
                    program
                        .run_with_args(&mut out, DEPTH, Host::Native, args)
                        .unwrap();
                    out
                };
                let expected = script();
                println!(
                    "{file} source_bytes={} output_bytes={}",
                    text.len(),
                    expected.len()
                );
                paired("run", samples, &expected, script, registers);
                Ok(Vec::new())
            })
            .unwrap();
            Ok(Vec::new())
        })
        .unwrap();
    }
}

// Use the non-rendering preview host on both sides. Compare the bytes
// emitted before a failure as well as the diagnostic and its phase.
// Ordinary stdout does not include the VM's private root vector.
fn coverage(lib: &Prelude, paths: impl Iterator<Item = String>) {
    let mut registers = 0;
    let mut scripts = 0;
    let mut rejected = 0;
    let mut empty = 0;
    let mut failures = 0;
    for file in paths {
        let path = Path::new(&file);
        let source: Arc<str> = fs::read_to_string(path).unwrap().into();
        let mut reference = Vec::new();
        let standard = lib.run_at(
            source.clone(),
            Some(path),
            &mut reference,
            DEPTH,
            Host::Preview,
            &[],
        );
        let mut output = Vec::new();
        let mut selected = None;
        let result = lib.run_selected(source, Some(path), false, true, |target| match target {
            RunTarget::Registers(p) => {
                registers += 1;
                selected = Some("registers");
                p.run_to(&mut output, DEPTH)?;
                Ok(Vec::new())
            }
            RunTarget::Script(s, _) => {
                scripts += 1;
                selected = Some("script");
                s.run_with_host(&mut output, DEPTH, Host::Preview)
            }
        });
        let mode = selected.unwrap_or_else(|| {
            if result.is_ok() {
                empty += 1;
                "empty"
            } else {
                rejected += 1;
                "rejected"
            }
        });
        let expected = format!("{:?}", standard.err());
        let observed = format!("{:?}", result.err());
        if output != reference || expected != observed {
            failures += 1;
            let first = reference
                .iter()
                .zip(&output)
                .take_while(|(x, y)| x == y)
                .count();
            eprintln!(
                "{file}: common prefix {first} bytes, lengths {} and {}, {expected} / {observed}",
                reference.len(),
                output.len()
            );
        }
        println!("{mode}\t{file}");
    }
    println!(
        "registers={registers} script={scripts} rejected={rejected} empty={empty} mismatches={failures}"
    );
    assert_eq!(failures, 0);
}

fn main() {
    let mut args = env::args().skip(1).peekable();
    if args.next_if(|s| s == "--coverage").is_some() {
        assert!(args.len() > 0, "cps_compare --coverage FILE...");
        return coverage(&Prelude::standard().unwrap(), args);
    }
    let datasets = args.next_if(|s| s == "--data").is_some();
    let use_dispatch = !datasets && args.next_if(|s| s == "--dispatch").is_some();
    let compile_only = !datasets && !use_dispatch && args.next_if(|s| s == "--compile").is_some();
    let samples: usize = args
        .next()
        .expect("cps_compare [--compile|--dispatch] SAMPLES FILE... | --data SAMPLES [GROUPED TRAIN TEST] | --coverage FILE...")
        .parse()
        .unwrap();
    assert!(samples > 0 && samples % 2 == 1 && (datasets || args.len() > 0));
    let lib = Prelude::standard().unwrap();
    let compared = if use_dispatch { "selected" } else { "CPS" };
    println!("samples={samples} microseconds/iteration median[min,max] standard {compared} ratio");
    if datasets {
        return data(&lib, samples, &args.collect::<Vec<_>>());
    }
    for file in args {
        if use_dispatch {
            dispatch(&lib, Path::new(&file), samples);
        } else {
            compare(&lib, Path::new(&file), samples, compile_only);
        }
    }
}
