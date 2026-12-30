//! Same queue, integer distances and neighbour order as ev/bfs.yu.
use std::hint::black_box;
use std::time::Instant;

fn bfs(w: i64) -> i64 {
    let mut dist = vec![-1_i64; (w * w) as usize];
    dist[0] = 0;
    let mut queue = vec![0_i64];
    let mut head = 0;
    let mut sum = 0;
    while head < queue.len() {
        let c = queue[head];
        head += 1;
        let d = dist[c as usize];
        sum += d;
        let x = c % w;
        let y = c / w;
        for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
            let a = x + dx;
            let b = y + dy;
            if a >= 0 && a < w && b >= 0 && b < w {
                let t = b * w + a;
                if dist[t as usize] < 0 && !(t * 7919 % 10 < 3 && t > 0) {
                    dist[t as usize] = d + 1;
                    queue.push(t);
                }
            }
        }
    }
    sum
}

fn main() {
    let count: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    for _ in 0..count {
        let start = Instant::now();
        let result = black_box(bfs(black_box(80)));
        let ns = start.elapsed().as_nanos();
        assert_eq!(result, 24360);
        println!("{result}\n{ns}");
    }
}
