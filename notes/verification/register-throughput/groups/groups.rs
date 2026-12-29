use std::io::{self, BufWriter, Write};

fn main() -> io::Result<()> {
    let path = std::env::args_os().nth(1).expect("input path");
    grouped(path.as_ref(), BufWriter::new(io::stdout().lock()))
}

pub fn grouped(path: &std::path::Path, mut out: impl Write) -> io::Result<()> {
    let input = std::fs::read_to_string(path)?;
    let mut groups = [(0_u64, 0_i64); 1000];
    let (mut count, mut total) = (0_u64, 0_i64);
    for row in input.lines().filter(|line| !line.is_empty()) {
        let (left, right) = row.split_once(',').expect("expected key,value");
        let key: usize = left.parse().expect("expected a key");
        let value: i64 = right.trim_end().parse().expect("expected a value");
        let (n, sum) = &mut groups[key];
        if value >= 5000 {
            *n += 1;
            *sum += value;
            count += 1;
            total += value;
        }
    }
    for (key, (n, sum)) in groups.into_iter().enumerate() {
        if n > 0 {
            writeln!(out, "({key}, {n}, {sum})")?;
        }
    }
    writeln!(out, "({count}, {total})")?;
    out.flush()
}
