//! Render the exact bit patterns supplied by decimal_check.py.
use std::io::{self, BufRead, Write};
use yu_core::recursive::branch::Value;

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let bits: u64 = line?.parse().unwrap();
        writeln!(out, "{}", Value::Float(bits))?;
    }
    out.flush()
}
