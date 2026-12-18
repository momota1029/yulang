//! Time repeated runs of checked scripts. Each line of input selects one case.
#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;
use std::{io, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let scripts = ["n", "(n:int)"]
        .into_iter()
        .flat_map(|param| {
            ["", "\nsay [1, 2]"].map(|list| {
                let source = format!(
                    "my fib {param} = if n < 2: n else: fib (n-1) + fib (n-2)\nsay (fib 26){list}"
                );
                lib.compile_script(source.into()).unwrap()
            })
        })
        .collect::<Vec<_>>();
    println!("ready");
    for line in io::stdin().lines() {
        let index: usize = line.unwrap().parse().unwrap();
        let mut out = Vec::new();
        let start = Instant::now();
        let roots = scripts[index].run(&mut out, 65536).unwrap();
        let elapsed = start.elapsed().as_nanos();
        if index % 2 == 0 {
            assert_eq!(out, b"121393\n");
            assert_eq!(roots, ["()"]);
        } else {
            assert_eq!(out, b"121393\n[1, 2]\n");
            assert_eq!(roots, ["()", "()"]);
        }
        println!("{elapsed}");
    }
}
