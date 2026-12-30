//! Require successful register compilation independently of the CLI fallback.
use std::{env, fs, io::Write};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

fn main() {
    let prelude = Prelude::standard().unwrap();
    let src = fs::read_to_string(env::args_os().nth(1).unwrap()).unwrap();
    let (script, registers) = prelude.compile_cps_at(src.into(), None).unwrap();
    let mut out = Vec::new();
    script
        .run_with_host(&mut out, 131072, Host::Preview)
        .unwrap();
    assert_eq!(registers.run(131072).unwrap(), out);
    let (observed, stats) = registers.observe(131072).unwrap();
    assert_eq!(observed, out);
    eprintln!("{} {}", stats.grouped_steps, stats.native_steps);
    std::io::stdout().write_all(&out).unwrap();
}
