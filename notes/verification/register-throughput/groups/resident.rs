//! Reopen the input and compute every group on each call. Keep the
//! compiled program alive, with a fresh host and result buffer per run.
use std::{fs, path::Path, time::Instant};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunTarget},
};

#[path = "../../../../crates/yu-core/native/allocator.rs"]
mod allocator;
#[allow(dead_code)]
mod groups;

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

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [name, input, mode, answer, rest @ ..] = args.as_slice() else {
        panic!()
    };
    assert_eq!(mode, "--resident");
    let expected = fs::read(answer).unwrap();
    let check = rest == ["--check"];
    let run = |grouped: &mut dyn FnMut(&mut Vec<u8>)| {
        for sample in 0..if check { 1 } else { 4 } {
            let start = (!check).then(|| (cpu_ns(), Instant::now()));
            let mut output = Vec::new();
            grouped(&mut output);
            let stats = start.map(|(cpu, instant)| (instant.elapsed().as_nanos(), cpu_ns() - cpu));
            assert_eq!(output, expected);
            if let Some((wall, cpu)) = stats {
                println!(
                    r#"{{"name":"{name}","sample":{sample},"wall_ns":{wall},"cpu_ns":{cpu}}}"#
                );
            } else {
                println!(r#"{{"name":"{name}","sample":0,"checked":true}}"#);
            }
        }
    };
    if name == "rust" {
        run(&mut |out| groups::grouped(Path::new(input), out).unwrap());
    } else {
        let source = include_str!("../../../../examples/16_grouped_file.yu");
        Prelude::standard()
            .unwrap()
            .run_selected(source.into(), None, false, true, |target| {
                let RunTarget::Registers(p) = target else {
                    panic!("expected the register VM")
                };
                run(&mut |out| {
                    p.run_with_args(out, 131072, Host::Native, std::slice::from_ref(input))
                        .unwrap()
                });
                Ok(Vec::new())
            })
            .unwrap();
    }
}
