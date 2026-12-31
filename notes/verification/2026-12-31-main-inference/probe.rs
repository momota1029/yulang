//! One standard prelude per revision. Source input is loaded outside
//! the measured region. Each check starts with a new script driver.
use std::{
    env, fs,
    io::{self, BufRead, Write},
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn cpu() -> u64 {
    // SAFETY: clock_gettime initializes the supplied timespec on success.
    unsafe {
        let mut t = std::mem::MaybeUninit::uninit();
        assert_eq!(
            libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, t.as_mut_ptr()),
            0
        );
        let ts = t.assume_init();
        ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64
    }
}

struct Input {
    name: String,
    batch: usize,
    files: Vec<(PathBuf, Arc<str>)>,
}

fn input(name: &str, batch: usize, files: impl IntoIterator<Item = PathBuf>) -> Input {
    let files = files
        .into_iter()
        .map(|p| {
            let src = fs::read_to_string(&p).unwrap();
            (p, src.into())
        })
        .collect::<Vec<_>>();
    assert!(!files.is_empty());
    Input {
        name: name.into(),
        batch,
        files,
    }
}

fn cases() -> Vec<Input> {
    let mut cases = Vec::new();
    for (name, file, count) in [
        ("stationarity", "stats/stationarity", 1),
        ("regression", "stats/regression", 1),
        ("pcatools", "bioc/pcatools", 1),
        ("stream", "21_streaming_fit", 8),
        ("fit", "22_variable_fit", 2),
    ] {
        cases.push(input(name, count, [format!("examples/{file}.yu").into()]));
    }
    let mut examples: Vec<_> = fs::read_dir("examples")
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            p.extension() == Some("yu".as_ref())
                && p.file_name()
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .get(..2)
                    .is_some_and(|s| s.parse::<usize>().is_ok_and(|n| n <= 20 || n == 23))
        })
        .collect();
    examples.sort();
    assert_eq!(examples.len(), 21);
    cases.push(input("examples", 4, examples));
    cases.push(input(
        "scripts",
        64,
        ["dense", "mix", "poly", "sum"].map(|f| format!("tools/script-time/{f}.yu").into()),
    ));
    let generated = PathBuf::from(env::var_os("YUAMI_WORKLOAD").unwrap());
    for name in [
        "algebra",
        "branches",
        "tuples",
        "records",
        "projections",
        "calls",
        "arrows",
        "callbacks",
        "callbacks2",
        "choices",
        "maps",
        "processors",
        "strings2",
    ] {
        cases.push(input(name, 24, [generated.join(format!("{name}.yu"))]));
    }
    cases
}

// Only for the self-contained generated corpus. Compare accepted and
// rejected programs, exported types, diagnostics and observable results.
// Native host services are disabled during the source-level run.
fn report(lib: &Prelude, path: &Path) {
    let text: Arc<str> = fs::read_to_string(path).unwrap().into();
    let name = path.file_name().unwrap().to_str().unwrap();
    let public = lib.check_at(text.clone(), Some(path), true);
    let plain = lib.check_at(text.clone(), Some(path), false);
    println!("{name} check {public:?} {:?}", plain.map(|p| p.0));
    match lib.inspect_at(text.clone(), Some(path)) {
        Ok((script, types)) => {
            let mut out = Vec::new();
            let result = script.run_with_host(&mut out, 65536, Host::Preview);
            println!(
                "{name} script {:?} {types:?} {result:?} {out:?}",
                script.warnings()
            );
        }
        Err(e) => println!("{name} script Err {e:?}"),
    }
    match lib.compile_cps_at(text, Some(path)) {
        Ok((script, p)) => {
            let mut out = Vec::new();
            let result = script.run_with_host(&mut out, 65536, Host::Preview);
            let cps = p.run(65536);
            println!(
                "{name} cps {:?} {result:?} {out:?} {cps:?}",
                script.warnings()
            );
        }
        Err(e) => println!("{name} cps Err {e:?}"),
    }
}

fn main() {
    let lib = Prelude::standard().unwrap();
    let mode = env::args().nth(1).unwrap_or_default();
    if mode == "--report" {
        for f in env::args().skip(2) {
            report(&lib, Path::new(&f));
        }
        return;
    }
    let inputs = cases();
    if mode == "--check" {
        for case in inputs {
            for (file, text) in case.files {
                let checked = lib
                    .check_at(text, Some(&file), false)
                    .unwrap_or_else(|e| panic!("{file:?} {e:?}"));
                println!("{file:?} {checked:?}");
            }
        }
        return;
    }
    let measure = |index: usize, count: usize| {
        let input = &inputs[index];
        let start = Instant::now();
        let begin = cpu();
        for _ in 0..count {
            for (file, text) in &input.files {
                let report = lib.check_at(text.clone(), Some(file), false);
                drop(report.unwrap_or_else(|e| panic!("{file:?} {e:?}")));
            }
        }
        (cpu() - begin, start.elapsed().as_nanos())
    };
    if mode == "--pair" {
        return pair(env::args().nth(2).expect("--pair AFTER"), &inputs, measure);
    }
    println!("ready");
    for line in io::stdin().lock().lines() {
        let request = line.unwrap();
        let (index, count) = request.split_once(' ').unwrap();
        let (thread_ns, wall_ns) = measure(index.parse().unwrap(), count.parse().unwrap());
        println!("{thread_ns} {wall_ns}");
        io::stdout().flush().unwrap();
    }
}

// Run as the baseline, pinned to one CPU. The candidate inherits its affinity.
fn pair(after: String, cases: &[Input], measure: impl Fn(usize, usize) -> (u64, u128)) {
    use std::process::{Command, Stdio};
    let cpu: u32 = fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|l| l.strip_prefix("Cpus_allowed_list:"))
        .unwrap()
        .trim()
        .parse()
        .expect("pin to one CPU with taskset -c");
    let mut child = Command::new(after)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut send = child.stdin.take().unwrap();
    let mut replies = io::BufReader::new(child.stdout.take().unwrap()).lines();
    let mut read = || replies.next().expect("candidate stopped").unwrap();
    assert_eq!(read(), "ready");
    for sample in 0..4 {
        for (index, input) in cases.iter().enumerate() {
            let (case, count) = (&input.name, input.batch);
            let chunks = count.min(8);
            assert_eq!(count % chunks, 0);
            let batch = count / chunks;
            let first = (sample + index) % 2;
            let mut totals = [(0u64, 0u128); 2];
            for chunk in 0..chunks {
                for turn in 0..2 {
                    let side = (first + chunk + turn) % 2;
                    let (thread, wall) = if side == 0 {
                        measure(index, batch)
                    } else {
                        writeln!(send, "{index} {batch}").unwrap();
                        let reply = read();
                        let (a, b) = reply.split_once(' ').unwrap();
                        (a.parse().unwrap(), b.parse().unwrap())
                    };
                    totals[side].0 += thread;
                    totals[side].1 += wall;
                }
            }
            for side in [first, 1 - first] {
                let build = ["baseline", "candidate"][side];
                let (cpu_ns, wall_ns) = totals[side];
                println!(
                    r#"{{"sample":{sample},"case":"{case}","build":"{build}","count":{count},"cpu_ns":{cpu_ns},"wall_ns":{wall_ns},"cpu":{cpu}}}"#
                );
            }
        }
    }
    drop(send);
    assert!(child.wait().unwrap().success());
}
