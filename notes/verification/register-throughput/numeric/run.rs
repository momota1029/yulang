//! Build each checked program once. The parent times batches of complete runs.
use std::io::{self, BufRead, Write};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunInput, RunTarget, cps::Program},
};

#[path = "../../../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn main() {
    let lib = Prelude::standard().unwrap();
    let sources = [
        include_str!("dot.yu"),
        include_str!("product.yu"),
        include_str!("../../../../tools/continuations/cps/workloads/fib.yu"),
        include_str!("division.yu"),
    ];
    let [dot, product, fib, division] =
        sources.map(|s| lib.compile_cps_program_at(s.into(), None).unwrap());
    let path = std::path::Path::new(file!()).with_file_name("gram.yu");
    RunInput::standard(&include_str!("gram.yu").into(), Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(gram) = target else {
                panic!("expected register execution");
            };
            serve([&dot, &product, gram, &fib, &division]);
            Ok(Vec::new())
        })
        .unwrap();
}

fn serve(programs: [&Program; 5]) {
    let mut out = io::stdout().lock();
    writeln!(out, "ready").unwrap();
    out.flush().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (idx, count) = line.split_once(' ').unwrap();
        let program = &programs[idx.parse::<usize>().unwrap()];
        let mut sum = 0.0;
        for _ in 0..count.parse::<usize>().unwrap() {
            let mut bytes = Vec::new();
            program
                .run_with_args(&mut bytes, 131072, Host::Native, &[])
                .unwrap();
            sum += std::str::from_utf8(&bytes)
                .unwrap()
                .trim()
                .parse::<f64>()
                .unwrap();
        }
        writeln!(out, "{sum}").unwrap();
        out.flush().unwrap();
    }
}
