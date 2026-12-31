//! Linux resident worker. The branch cases follow tools/script-time/compile.rs.
use std::{
    env, fs,
    io::{self, BufRead, Write},
    path::Path,
    sync::Arc,
    time::Instant,
};
use yu_core::{
    effect::nominal::syntax::Prelude,
    interval::Base,
    recursive::branch::{Expr, Function, Program, Signature, Union, Value},
};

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

const N: usize = 1024;
fn functions(case: usize) -> Vec<Function> {
    (0..N)
        .map(|i| {
            let arg = Expr::Read(0);
            let body = match case {
                0 => arg,
                1 | 2 => Expr::Branch(
                    Box::new(Expr::Literal(Value::Bit(true))),
                    Box::new(if case == 1 {
                        Expr::Literal(Value::Num(7.into()))
                    } else {
                        arg
                    }),
                    Box::new(Expr::Call((i + 1) % N, Box::new(Expr::Read(0)))),
                ),
                _ => unreachable!(),
            };
            Function {
                bindings: vec![],
                body,
            }
        })
        .collect()
}

fn validate(program: Program, case: usize) {
    let expected = Signature {
        lower: if case == 1 {
            Union::atom(Base::Int)
        } else {
            Union::NEVER
        },
        upper: Union::ALL,
        forwards: case != 1,
    };
    for i in 0..N {
        assert_eq!(program.signature(i), Some(expected));
    }
    assert_eq!(program.image().entries().count(), 5 * N);
}

// Distinct scalar member demands on successive, overlapping dataflow prefixes.
fn overlap() -> String {
    let mut s = String::from(
        "role Score 'a:
    type val
    our a.score: val
impl Score int {type val=int; our x.score=x}
impl Score float {type val=int; our x.score=0}
our batch flag =
    my x0=0\n",
    );
    let mut reads = Vec::new();
    for i in 1..=256 {
        s.push_str(&format!("    my x{i}=if flag: x{} else: {i}\n", i - 1));
        reads.push(format!("x{i}.score"));
    }
    s + "    [" + &reads.join(",") + "]\nsay: batch true\n"
}

// Each successive addition carries forward the preceding result and reuses y.
fn arithmetic() -> String {
    let mut s = String::from("our batch x y =\n    my x1=x+y\n");
    for i in 2..=256 {
        s.push_str(&format!("    my x{i}=x{}+y\n", i - 1));
    }
    s + "    x256\nsay: batch 1 2\n"
}

// Exercise a single union, separate outputs, and shared intermediates
// with both addition and multiplication. Open each at sixteen sites.
fn wide(case: usize) -> String {
    let (head, item, tail) = match case {
        0 => ("[", "x", "]"),
        1 => ("(", "x", ")"),
        2 => ("\n    my a=x+1\n    my b=x*2\n    [", "a+b", "]"),
        _ => unreachable!(),
    };
    let body = (0..128)
        .map(|i| format!("{item}+{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let mut src = format!("our wide x = {head}{body}{tail}\n");
    for i in 0..16 {
        src.push_str(&format!("my r{i} = wide {i}\n"));
    }
    src
}

// Distinct parameters prevent the projection from merging the 128
// operations into a single arithmetic requirement.
fn distinct(left: char, right: char) -> String {
    let names = (0..128)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let items = (0..128)
        .map(|i| format!("x{i}+1"))
        .collect::<Vec<_>>()
        .join(",");
    let args = (0..128)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let mut src = format!("our wide ({names}) = {left}{items}{right}\n");
    for i in 0..16 {
        src.push_str(&format!("my r{i} = wide ({args})\n"));
    }
    src
}

fn main() {
    let lib = Prelude::standard().unwrap();
    if env::args().nth(1).as_deref() == Some("--sources") {
        for file in env::args().skip(2) {
            let src = fs::read_to_string(&file).unwrap();
            let result = lib.check_at(src.into(), Some(Path::new(&file)), true);
            println!("{file} {result:?}");
        }
        for bad in [
            "my x: int = true",
            "our f x=x+1\nsay: f true",
            "struct pair {lo: int, hi: int}\nmy p = pair {lo: 1, hi: 2}\nsay: ([p], 0, p)",
        ] {
            println!("{bad:?} {:?}", lib.check_at(bad.into(), None, true));
        }
        return;
    }
    let mut inputs: Vec<(Option<&Path>, Arc<str>)> = [
        "examples/stats/stationarity.yu",
        "examples/stats/regression.yu",
    ]
    .into_iter()
    .map(|f| (Some(Path::new(f)), fs::read_to_string(f).unwrap().into()))
    .collect();
    inputs.push((None, overlap().into()));
    inputs.push((None, arithmetic().into()));
    let broad = env::var_os("YUAMI_WIDE_PROBE").is_some();
    if broad {
        inputs.extend((0..3).map(|i| (None, wide(i).into())));
        inputs.push((None, distinct('[', ']').into()));
        inputs.push((None, distinct('(', ')').into()));
    }
    if env::args().nth(1).as_deref() == Some("--check") {
        for (file, text) in inputs {
            let report = lib.check_at(text.clone(), file, true).unwrap();
            assert_eq!(
                format!("{:?}", report.0),
                format!("{:?}", lib.check_at(text.clone(), file, false).unwrap().0)
            );
            println!("{file:?} {} {report:?}", text.len());
        }
        for i in 0..3 {
            validate(Program::compile(functions(i)).unwrap(), i);
        }
        return;
    }
    let measure = |index: usize, count: usize| {
        let (mut thread_ns, mut wall_ns) = (0, 0);
        for _ in 0..count {
            let args = (index >= inputs.len()).then(|| functions(index - inputs.len()));
            let start = Instant::now();
            let begin = cpu();
            let result = args.map(Program::compile);
            let checked = inputs
                .get(index)
                .map(|(file, text)| lib.check_at(text.clone(), *file, false));
            thread_ns += cpu() - begin;
            wall_ns += start.elapsed().as_nanos();
            if let Some(result) = result {
                validate(result.unwrap(), index - inputs.len());
            }
            if let Some(report) = checked {
                drop(report.unwrap());
            }
        }
        (thread_ns, wall_ns)
    };
    if env::args().nth(1).as_deref() == Some("--pair") {
        return pair(env::args().nth(2).expect("--pair AFTER"), broad, measure);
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
// Match compare.py --repeat-small 16, alternating the lead within short cases.
fn pair(after: String, broad: bool, measure: impl Fn(usize, usize) -> (u64, u128)) {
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
    let mut cases = vec![
        ("stationarity", 1),
        ("regression", 1),
        ("overlap", 16),
        ("arithmetic", 16),
    ];
    if broad {
        cases.extend([
            ("wide-array", 16),
            ("wide-tuple", 16),
            ("wide-mixed", 16),
            ("distinct-array", 16),
            ("distinct-tuple", 16),
        ]);
    }
    cases.extend([
        ("independent", 512),
        ("constant-cycle", 512),
        ("forward-cycle", 512),
    ]);
    for sample in 0..4 {
        for offset in 0..cases.len() {
            // ProgramPass retains the last standard context per thread.
            // Keep the two statistics programs in the same order every
            // round of the broader comparison, including warm-up.
            let index = if broad {
                offset
            } else {
                (sample + offset) % cases.len()
            };
            let (case, count) = cases[index];
            let chunks = count.min(8);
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
