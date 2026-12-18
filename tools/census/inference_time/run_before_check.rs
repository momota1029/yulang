//! Compare the time to the first write with the time to a checked return.
//! Use the same standard library and the same VM in both paths.
use std::{
    fmt::Write as _,
    io::{self, Write},
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[derive(Default)]
struct Output {
    first: Option<Instant>,
    bytes: Vec<u8>,
}

impl Write for Output {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if !bytes.is_empty() {
            self.first.get_or_insert_with(Instant::now);
        }
        self.bytes.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn source() -> Arc<str> {
    let mut source = String::new();
    for i in 0..512 {
        writeln!(source, "my f{i} x = if x < {}: x + 1 else: x - 1", i + 42).unwrap();
    }
    source.push_str("say: f0 41\n");
    for i in 1..128 {
        writeln!(source, "f{i} 41").unwrap();
    }
    source.into()
}

fn run(lib: &Prelude, text: Arc<str>, staged: bool) -> (u128, u128) {
    let mut output = Output::default();
    let start = Instant::now();
    let roots = if staged {
        lib.run_at(text, None, &mut output, 65_536, Host::Native, &[])
            .unwrap()
    } else {
        let script = lib.compile_at(text, None, false).unwrap();
        script.run(&mut output, 65_536).unwrap()
    };
    let total = start.elapsed();
    assert_eq!(output.bytes, b"42\n");
    assert_eq!(roots.len(), 128);
    assert_eq!(roots[0], "()");
    assert!(roots[1..].iter().all(|r| r == "42"));
    let first = output.first.unwrap().duration_since(start);
    (first.as_nanos(), total.as_nanos())
}

fn main() {
    let lib = Prelude::standard().unwrap();
    let text = source();
    println!("bytes {}", text.len());
    for round in 0..=3 {
        for staged in [round % 2 == 0, round % 2 != 0] {
            let (first, total) = run(lib, text.clone(), staged);
            if round != 0 {
                let path = if staged { "staged" } else { "full" };
                println!("{round} {path} {first} {total}");
            }
        }
    }
}
