use std::{hint::black_box, io::BufRead, time::Instant};

fn main() {
    let op = std::env::args().nth(1).unwrap().parse::<u8>().unwrap();
    let expected = std::env::args().nth(2).unwrap().parse::<f64>().unwrap();
    let xs = (0..200_000)
        .map(|i| 0.25 * f64::from(i % 1021) - 112.0)
        .collect::<Vec<_>>();
    println!("ready");
    for line in std::io::stdin().lock().lines() {
        line.unwrap();
        let start = Instant::now();
        let x = black_box(&xs);
        let result = match op {
            0 => x.iter().filter(|&&a| a > 0.0).count() as f64,
            1 => x.iter().enumerate().fold(
                17i64,
                |s, (i, &a)| {
                    if a > 0.0 { s + i as i64 } else { s }
                },
            ) as f64,
            2 => x.iter().fold(17.0, |s, &a| if a > 0.0 { s + a } else { s }),
            _ => unreachable!(),
        };
        black_box(result);
        let ns = start.elapsed().as_nanos();
        assert_eq!(result, expected);
        println!("{ns}");
    }
}
