//! Replay independent, already aligned scalar graphs. Skip empty sweeps
//! with hindsight. This is a scheduling experiment, not the script driver.
#[allow(dead_code)]
mod handoff;
use handoff::{measure, pin, receive};
use std::hint::black_box;
use std::sync::mpsc::sync_channel;

const NONE: u8 = 128;
fn implied(x: u8) -> u8 {
    if x & 4 != 0 {
        3
    } else if x & 2 != 0 {
        1
    } else {
        0
    }
}
fn meet(x: u8, y: u8) -> u8 {
    if x == NONE {
        return y;
    }
    let z = (x | implied(x)) & (y | implied(y));
    z & !implied(z)
}

struct Job {
    input: usize,
    caps: Vec<u8>,
    before: Vec<Vec<usize>>,
    seeds: Vec<usize>,
    raw: bool,
}
#[derive(Default)]
struct Scratch {
    caps: Vec<u8>,
    words: Vec<u64>,
    stack: Vec<usize>,
}
impl Scratch {
    fn push(&mut self, i: usize, raw: bool) {
        if raw {
            self.stack.push(i);
            return;
        }
        let w = i / 64;
        if self.words[w] == 0 {
            self.stack.push(w);
        }
        self.words[w] |= 1 << (i % 64);
    }
    fn pop(&mut self, raw: bool) -> Option<usize> {
        if raw {
            return self.stack.pop();
        }
        let w = *self.stack.last()?;
        let bit = self.words[w].ilog2() as usize;
        self.words[w] ^= 1 << bit;
        if self.words[w] == 0 {
            self.stack.pop();
        }
        Some(64 * w + bit)
    }
    fn solve(&mut self, j: &Job) -> usize {
        self.caps.clone_from(&j.caps);
        self.words.resize(j.caps.len().div_ceil(64), 0);
        // A completed sweep drained all active words, including resized ones.
        for &i in &j.seeds {
            self.push(i, j.raw);
        }
        let mut visits = 0;
        while let Some(i) = self.pop(j.raw) {
            let sent = self.caps[i];
            for &v in &j.before[i] {
                visits += 1;
                let merged = meet(self.caps[v], sent);
                if merged != self.caps[v] {
                    self.caps[v] = merged;
                    if j.raw || !j.before[v].is_empty() {
                        self.push(v, j.raw);
                    }
                }
            }
        }
        black_box(&self.caps);
        visits
    }
    fn run(&mut self, jobs: &[Job]) -> u64 {
        jobs.iter().map(|j| self.solve(j) as u64).sum()
    }
}

fn read(path: &str) -> (Vec<Job>, u64) {
    let mut jobs = Vec::new();
    let mut scratch = Scratch::default();
    let mut total = 0;
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let mut it = line
            .split_ascii_whitespace()
            .map(|t| t.parse::<usize>().unwrap());
        let input = it.next().unwrap();
        let n = it.next().unwrap();
        let count = it.next().unwrap();
        let mut caps = || {
            (0..n)
                .map(|_| u8::try_from(it.next().unwrap()).unwrap())
                .collect::<Vec<_>>()
        };
        let initial = caps();
        let expected = caps();
        let mut before = vec![Vec::new(); n];
        while let Some(a) = it.next() {
            before[it.next().unwrap()].push(a);
        }
        let seeds = (0..n)
            .filter(|&i| initial[i] != NONE && !before[i].is_empty())
            .collect();
        let raw = initial.iter().any(|&x| x & implied(x) != 0);
        let job = Job {
            input,
            caps: initial,
            before,
            seeds,
            raw,
        };
        assert_eq!(scratch.solve(&job), count);
        assert_eq!(scratch.caps, expected);
        jobs.push(job);
        total += count as u64;
    }
    (jobs, total)
}

fn compare(group: &str, jobs: &[Job], expected: u64, width: usize, helper: usize, repeat: bool) {
    // Never cross an input boundary. A wide batch splits the work in two,
    // by count, with no knowledge of the relative costs of the graphs.
    let batches: Vec<_> = jobs
        .chunk_by(|a, b| a.input == b.input)
        .flat_map(|f| f.chunks(width))
        .collect();
    let n = batches.len();
    assert!(n > 0);
    std::thread::scope(|scope| {
        let (tx, rx) = sync_channel::<&[Job]>(1);
        let (ack, replies) = sync_channel::<u64>(1);
        let worker = scope.spawn(move || {
            pin(helper);
            let mut s = Scratch::default();
            ack.send(0).unwrap();
            while let Ok(first) = rx.recv() {
                ack.send(s.run(first)).unwrap();
                for _ in 1..n {
                    ack.send(s.run(receive(&rx, true))).unwrap();
                }
            }
        });
        replies.recv().unwrap();
        let mut left = Scratch::default();
        let mut right = Scratch::default();
        let mut direct = || left.run(jobs);
        let mut paired = || {
            let mut total = 0;
            for batch in &batches {
                let (a, b) = batch.split_at(batch.len().div_ceil(2));
                tx.send(a).unwrap();
                total += right.run(b) + receive(&replies, true);
            }
            total
        };
        assert_eq!(direct(), expected);
        assert_eq!(paired(), expected);
        let rounds = if repeat { 16 } else { 1 };
        let timed = |f: &mut dyn FnMut() -> u64| {
            measure(|| (0..rounds).map(|_| f()).sum(), expected * rounds)
        };
        let pairs = if repeat { 5 } else { 3 };
        for pair in 1..=pairs {
            let (first, (dw, dc), (ow, oc)) = if (pair % 2 == 1) == ((width == 1) != repeat) {
                ("direct", timed(&mut direct), timed(&mut paired))
            } else {
                let off = timed(&mut paired);
                ("paired", timed(&mut direct), off)
            };
            println!(
                "{group},{width},{pair},{first},{},{n},{expected},{dw},{ow},{dc},{oc}",
                jobs.len()
            );
        }
        drop(tx);
        worker.join().unwrap();
    });
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 5, "kernel MAIN_CPU HELPER_CPU COLD WARM");
    let main = args[1].parse().unwrap();
    let helper = args[2].parse().unwrap();
    assert_ne!(main, helper);
    pin(main);
    let repeat = std::env::var_os("YUAMI_BATCH_REPEAT").is_some();
    println!(
        "group,width,pair,first,graphs,batches,visits,direct_wall_ns,paired_wall_ns,direct_cpu_ns,paired_cpu_ns"
    );
    for (group, path) in [("cold", &args[3]), ("warm", &args[4])] {
        let (jobs, total) = read(path);
        for width in if repeat { [32, 1] } else { [1, 32] } {
            compare(group, &jobs, total, width, helper, repeat);
        }
    }
}
