//! Linux. Retain the checked input but create a fresh VM and output per run.
use std::{
    fs,
    io::{self, BufRead, Write},
    path::PathBuf,
    time::Instant,
};
use yu_core::effect::nominal::syntax::script::{Host, RunInput, RunTarget};

#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn cpu_ns() -> i64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: the clock writes a single timespec into this live local.
    assert_eq!(
        unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t) },
        0
    );
    t.tv_sec * 1_000_000_000 + t.tv_nsec
}

fn main() {
    assert_eq!(std::env::var("YUAMI_CACHE").unwrap(), "off");
    let mut requests = io::stdin().lock().lines();
    println!("ready");
    while let Some(request) = requests.next() {
        let path = PathBuf::from(request.unwrap())
            .with_extension("yu")
            .canonicalize()
            .unwrap();
        let src = fs::read_to_string(&path).unwrap().into();
        let input = RunInput::standard(&src, Some(&path), true, true).unwrap();
        input
            .execute(|target| {
                let kind = match target {
                    RunTarget::Registers(_) => "registers",
                    RunTarget::Script(_, None) => "script",
                    _ => panic!("unexpected render target"),
                };
                println!("case\t{kind}");
                io::stdout().flush().unwrap();
                for command in requests.by_ref() {
                    let command = command.unwrap();
                    if command == "end" {
                        break;
                    }
                    assert_eq!(command, "run");
                    let mut out = Vec::new();
                    let start_cpu = cpu_ns();
                    let start = Instant::now();
                    match target {
                        RunTarget::Registers(p) => {
                            p.run_with_args(&mut out, 65536, Host::Native, &[])?
                        }
                        RunTarget::Script(s, None) => {
                            s.run_with_args(&mut out, 65536, Host::Native, &[])?;
                        }
                        _ => unreachable!(),
                    }
                    let wall = start.elapsed().as_nanos();
                    let cpu = cpu_ns() - start_cpu;
                    let result = std::str::from_utf8(&out)
                        .unwrap()
                        .strip_suffix('\n')
                        .unwrap();
                    assert!(!result.contains(['\n', '\r', '\t']));
                    println!("{wall}\t{cpu}\t{result}");
                    io::stdout().flush().unwrap();
                }
                Ok(Vec::new())
            })
            .unwrap();
        println!("done");
        io::stdout().flush().unwrap();
    }
}
