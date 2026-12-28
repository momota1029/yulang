use std::{fs::read_to_string, hint::black_box, io::BufRead, time::Instant};

fn main() {
    let mut args = std::env::args_os().skip(1);
    let mut read = || read_to_string(args.next().unwrap()).unwrap();
    let xs: Vec<f64> = read().lines().map(|s| s.parse().unwrap()).collect();
    let expected: Vec<usize> = read().lines().map(|s| s.parse().unwrap()).collect();
    assert_eq!((xs.len(), expected.len()), (65_536, 65_536));
    println!("ready");
    for line in std::io::stdin().lock().lines() {
        line.unwrap();
        let start = Instant::now();
        let x = black_box(&xs);
        let mut ids: Vec<_> = (0..x.len()).collect();
        ids.sort_by(|&a, &b| x[a].partial_cmp(&x[b]).unwrap());
        let ns = start.elapsed().as_nanos();
        assert_eq!(ids, expected);
        println!("{ns}");
    }
}
