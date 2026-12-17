//! Time the entire partition, including the destruction of temporary and result tables.
mod generated;
mod original;

use std::hint::black_box;
use std::time::Instant;

fn duration<T>(reps: usize, f: impl Fn() -> T) -> u128 {
    let start = Instant::now();
    for _ in 0..reps {
        black_box(f());
    }
    start.elapsed().as_nanos() / reps as u128
}

fn compare(shape: &str, edges: &[Vec<usize>], pending: &[usize]) {
    let n = edges.len();
    let e = edges.iter().map(Vec::len).sum::<usize>();
    let reps = (120_000 / (n + e)).max(1);
    let old = || original::partition(black_box(edges), black_box(pending).iter().copied());
    let new = || generated::partition(black_box(edges), black_box(pending).iter().copied());
    {
        let x = old();
        let y = new();
        assert_eq!(x.index, y.index);
        assert_eq!(x.members, y.members);
        assert_eq!(x.safe, y.safe);
    }
    let mut a = [0; 11];
    let mut b = [0; 11];
    for i in 0..11 {
        if i % 2 == 0 {
            a[i] = duration(reps, old);
            b[i] = duration(reps, new);
        } else {
            b[i] = duration(reps, new);
            a[i] = duration(reps, old);
        }
    }
    a.sort_unstable();
    b.sort_unstable();
    println!(
        "{shape}\t{n}\t{e}\t{}\t{reps}\t{}\t{}\t{:.3}",
        pending.len(),
        a[5],
        b[5],
        a[5] as f64 / b[5] as f64
    );
}

fn main() {
    println!("shape\tvertices\tedges\tpending\trepetitions\toriginal_ns\tgenerated_ns\tratio");
    for n in [64, 4096, 65536] {
        for shape in ["chain", "cycle", "fan", "parallel"] {
            let graph: Vec<Vec<usize>> = (0..n)
                .map(|i| match shape {
                    "chain" => (i + 1..n).take(1).collect(),
                    "cycle" => vec![(i + 1) % n],
                    "fan" if i == 0 => (1..n).collect(),
                    "fan" => vec![],
                    "parallel" => vec![(i + 1) % n; 8],
                    _ => unreachable!(),
                })
                .collect();
            compare(shape, &graph, &[]);
            compare(shape, &graph, &[n - 1]);
        }
    }
}
