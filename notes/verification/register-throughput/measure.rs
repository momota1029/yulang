//! One resident worker per release. Only the requested phase and its
//! output checks are timed. CLOCK_THREAD_CPUTIME_ID excludes descheduling.
use std::{
    hint::black_box,
    io::{self, BufRead, Write},
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::Prelude;
use yu_syntax::{
    SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot, SyntaxEnvironment,
    SyntaxEnvironmentKey, parse_file, scan_header,
};

#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn main() {
    let prelude: Arc<str> = include_str!("../../../lib/std/prelude.yu").into();
    let header = scan_header(prelude.clone());
    let env = Arc::new(
        SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(1),
            [(SyntaxDependencySlot::from_index(0).unwrap(), &header)],
            Arc::from([SyntaxDependencyProvenance::new(
                "std".into(),
                SourceRevision::UNTRACKED,
            )]),
        )
        .unwrap(),
    );
    let src: Arc<str> = include_str!("../../../examples/22_variable_fit.yu").into();
    let parse = || parse_file(src.clone(), Arc::new(scan_header(src.clone())), env.clone());
    let file = parse();
    assert!(file.syntax_diagnostics().unwrap().is_empty());
    assert_eq!(file.green().to_string(), &*src);
    let lib = Prelude::standard().unwrap();
    let division = include_str!("numeric/division.yu").trim_end();
    let answer = |n: i64| {
        let sum = (1..=n).map(|i| i / -7 + (-i) % 13).sum::<i64>();
        format!("{sum}\n")
    };
    let cases = [
        (
            r#"my xs = (0..<8192).fold [] (\acc i -> [i] + acc)
say: (builtin::length xs, xs[0], xs[8191])"#,
            "(8192, 8191, 0)\n".to_owned(),
        ),
        (
            r#"my sum(acc: int, xs: list int): int = case xs:
    [] -> acc
    [..rest, x] -> sum(acc+x, rest)
say: sum 0 [..(1..8192)]"#,
            format!("{}\n", 8192 * 8193 / 2),
        ),
        (division, answer(60000)),
        (
            r#"my walk (n:int) (x:float) =
    if n == 0: x
    else: walk (n - 1) (0.5 * x + 1)
say: walk 60000 6.0"#,
            "2.0\n".to_owned(),
        ),
        (
            r#"my run count = {
    my switch n a b = if n == 0: a else: switch (n - 1) b a
    switch count 7 13
}
say: run 60000"#,
            "7\n".to_owned(),
        ),
        (
            include_str!("../../../tools/continuations/cps/workloads/fib.yu"),
            "46368\n".to_owned(),
        ),
    ];
    let programs = cases.map(|(source, expected)| {
        let p = lib.compile_cps_program_at(source.into(), None).unwrap();
        (p, expected)
    });
    // Optional extra programs start after the two syntax cases. Build
    // them and compute their independent integer answers before timing.
    let extra: Vec<_> = std::env::args()
        .skip(1)
        .map(|length| {
            let n: i64 = length.parse().unwrap();
            let src = division.replace("60000", &length);
            let program = lib.compile_cps_program_at(src.into(), None).unwrap();
            (program, answer(n))
        })
        .collect();
    let mut out = io::stdout().lock();
    writeln!(out, "ready").unwrap();
    out.flush().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (case, count) = line.split_once(' ').unwrap();
        let count: usize = count.parse().unwrap();
        let idx: usize = case.parse().unwrap();
        let cpu = now();
        let start = Instant::now();
        for _ in 0..count {
            match idx {
                6 => {
                    black_box(scan_header(prelude.clone()));
                }
                7 => {
                    black_box(parse());
                }
                _ => {
                    let (program, expected) = if idx >= 8 {
                        &extra[idx - 8]
                    } else {
                        &programs[idx]
                    };
                    let bytes = program.run(131072).unwrap();
                    assert_eq!(bytes, expected.as_bytes());
                }
            }
        }
        let elapsed = start.elapsed().as_nanos();
        writeln!(out, "{} {elapsed}", now() - cpu).unwrap();
        out.flush().unwrap();
    }
}

fn now() -> i64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: clock_gettime writes one live timespec on success.
    assert_eq!(
        unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut t) },
        0
    );
    t.tv_sec * 1_000_000_000 + t.tv_nsec
}
