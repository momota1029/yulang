//! Reopen the input and compute every group on each call. Keep the
//! compiled program alive, with a fresh host and result buffer per run.
use std::{fs, path::Path, time::Instant};
use yu_core::effect::nominal::syntax::script::{Host, RunInput, RunTarget};

#[path = "../../../../../crates/yu-core/native/allocator.rs"]
mod allocator;
use std::{collections::HashMap, io::Write};

fn cpu_ns() -> i64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: clock_gettime writes a single live timespec.
    assert_eq!(
        unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t) },
        0
    );
    t.tv_sec * 1_000_000_000 + t.tv_nsec
}

fn usage() -> libc::rusage {
    // SAFETY: Linux rusage contains integer fields and accepts all-zero
    // initialization. getrusage writes one record into this live buffer.
    let mut record: libc::rusage = unsafe { std::mem::zeroed() };
    assert_eq!(
        unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut record) },
        0
    );
    record
}

fn timeval_ns(t: libc::timeval) -> i64 {
    t.tv_sec * 1_000_000_000 + t.tv_usec * 1_000
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [name, input, answer, rest @ ..] = args.as_slice() else {
        panic!()
    };
    let expected = fs::read(answer).unwrap();
    let paired = rest.last().is_some_and(|s| s == "--paired");
    let check = rest.first().is_some_and(|s| s == "--check");
    let count = if paired {
        let mut line = String::new();
        std::io::stdin().read_line(&mut line).unwrap();
        line.trim().parse::<usize>().unwrap()
    } else {
        if check { 1 } else { 4 }
    };
    let run = |engine: &str, grouped: &mut dyn FnMut(&mut Vec<u8>)| {
        if !check {
            // Resolve the probes before the first sample, including warm-up.
            let _ = (usage(), cpu_ns(), Instant::now());
        }
        for sample in 0..count {
            if paired {
                let mut line = String::new();
                std::io::stdin().read_line(&mut line).unwrap();
                assert_eq!(line.trim(), sample.to_string());
            }
            // The microsecond-resolution usage deltas bracket both clocks.
            let before = (!check).then(usage);
            let start = (!check).then(|| (cpu_ns(), Instant::now()));
            let mut output = Vec::new();
            grouped(&mut output);
            let stats = start.map(|(cpu, instant)| (instant.elapsed().as_nanos(), cpu_ns() - cpu));
            let after = (!check).then(usage);
            assert_eq!(output, expected);
            if let (Some((wall, cpu)), Some(a), Some(b)) = (stats, before, after) {
                println!(
                    concat!(
                        r#"{{"name":"{}","sample":{},"engine":"{}","wall_ns":{},"cpu_ns":{},"#,
                        r#""user_ns":{},"sys_ns":{},"minor_faults":{},"major_faults":{},"#,
                        r#""voluntary_switches":{},"involuntary_switches":{}}}"#
                    ),
                    name,
                    sample,
                    engine,
                    wall,
                    cpu,
                    timeval_ns(b.ru_utime) - timeval_ns(a.ru_utime),
                    timeval_ns(b.ru_stime) - timeval_ns(a.ru_stime),
                    b.ru_minflt - a.ru_minflt,
                    b.ru_majflt - a.ru_majflt,
                    b.ru_nvcsw - a.ru_nvcsw,
                    b.ru_nivcsw - a.ru_nivcsw,
                );
            } else {
                println!(r#"{{"name":"{name}","sample":0,"engine":"{engine}","checked":true}}"#);
            }
            if paired {
                std::io::stdout().flush().unwrap();
            }
        }
    };
    if name == "rust" {
        run("rust", &mut |out| grouped(input, out));
        return;
    }
    let source = include_str!("table.yu").into();
    let path = Path::new(file!()).with_file_name("table.yu");
    let args = std::slice::from_ref(input);
    RunInput::standard(&source, Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            match target {
                RunTarget::Registers(program) => run("registers", &mut |out| {
                    program
                        .run_with_args(out, 131072, Host::Native, args)
                        .unwrap();
                }),
                RunTarget::Script(program, _) => run("script", &mut |out| {
                    program
                        .run_with_args(out, 131072, Host::Native, args)
                        .unwrap();
                }),
            }
            Ok(Vec::new())
        })
        .unwrap();
}

// The comparison input is valid, unquoted and has three known columns.
fn grouped(input: &str, out: &mut Vec<u8>) {
    let text = fs::read_to_string(input).unwrap();
    let mut codes = HashMap::new();
    let mut groups = Vec::new();
    let mut lines = text.lines();
    assert_eq!(lines.next(), Some("shop,price,units"));
    for line in lines {
        let (name, rest) = line.split_once(',').unwrap();
        let (price, units) = rest.split_once(',').unwrap();
        let p: f64 = price.parse().unwrap();
        let q: f64 = units.parse().unwrap();
        let i = *codes.entry(name).or_insert_with(|| {
            groups.push((name, 0_u64, 0.0_f64, 0.0_f64));
            groups.len() - 1
        });
        let (_, n, qty, revenue) = &mut groups[i];
        *n += 1;
        *qty += q;
        *revenue += p * q;
    }
    for (name, n, qty, total) in groups {
        writeln!(out, "({name}, {n}, {qty:?}, {total:?})").unwrap();
    }
}
