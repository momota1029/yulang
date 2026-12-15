#[path = "yu-local-after.rs"]
mod new;
#[path = "yu-local-before.rs"]
mod old;
use std::{hint::black_box, time::Instant};

fn compare(edges: &[Vec<usize>], pending: &[usize]) {
    let a = old::partition(edges, pending.iter().copied());
    let b = new::partition(edges, pending.iter().copied());
    assert_eq!(a.members, b.members);
    assert_eq!(a.index, b.index);
    assert_eq!(a.safe, b.safe);
}

fn main() {
    for mask in 0..65536 {
        let edges: Vec<Vec<_>> = (0..4)
            .map(|i| (0..4).filter(|j| mask & (1 << (4 * i + j)) != 0).collect())
            .collect();
        compare(&edges, &[]);
        compare(&edges, &[0, 3]);
    }
    let edges: Vec<Vec<usize>> = (0..65536)
        .map(|i| {
            let mut e = vec![i ^ 1];
            if i >= 2 {
                e.push(i - 2)
            }
            if i >= 128 {
                e.push(i - 128)
            }
            e
        })
        .collect();
    compare(&edges, &[]);
    compare(&edges, &[32]);
    let measure = |newer: bool| {
        let start = Instant::now();
        if newer {
            black_box(new::partition(black_box(&edges), std::iter::empty()));
        } else {
            black_box(old::partition(black_box(&edges), std::iter::empty()));
        }
        start.elapsed().as_nanos()
    };
    println!("round,old_ns,new_ns");
    for i in 0..4 {
        let first = measure(i % 2 != 0);
        let second = measure(i % 2 == 0);
        let (a, b) = if i % 2 == 0 {
            (first, second)
        } else {
            (second, first)
        };
        println!("{i},{a},{b}");
    }
}
