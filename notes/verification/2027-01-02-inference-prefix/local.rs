// Model the table work in isolation with the observed cut sizes. The nodes
// are real syntax nodes from generated bindings, not actual solver inputs.
mod prefix;
use prefix::{Cursor, End, Keys, Origins, Tables};
use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;
use yu_syntax::{SyntaxEnvironment, SyntaxNode as Node, parse_file, scan_header};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

type Origin = (usize, Node, String);
type Saved = Tables<Node, Origin>;

#[derive(Default)]
struct Live {
    keys: Keys<Node>,
    origins: Origins<Origin>,
}

impl Live {
    fn append(&mut self, nodes: &[Node], end: End) {
        let start = self.end();
        for n in &nodes[start.keys..end.keys] {
            self.keys.bind(n);
        }
        for (i, n) in nodes
            .iter()
            .enumerate()
            .take(end.origins)
            .skip(start.origins)
        {
            self.origins.push((i, n.clone(), format!("binding v{i}")));
        }
    }

    fn end(&self) -> End {
        End::now(&self.keys, &self.origins)
    }

    fn snapshot(&self) -> Saved {
        let mut refs: Vec<_> = self
            .keys
            .borrow()
            .iter()
            .map(|(n, v)| (u64::MAX - *v, n.clone()))
            .collect();
        refs.sort_unstable_by_key(|x| x.0);
        assert!(refs.iter().enumerate().all(|(i, (n, _))| i as u64 == *n));
        Saved {
            keys: refs.into_iter().map(|(_, n)| n).collect(),
            origins: self.origins.to_vec(),
        }
    }
}

fn pass(nodes: &[Node], ends: &[End], saved: &[Saved], delta: bool, warm: bool) {
    let mut live = Live::default();
    let mut cursor = Cursor::default();
    let mut record = Vec::new();
    let mut lengths = Vec::new();
    for (i, &end) in ends.iter().enumerate() {
        live.append(nodes, end);
        if delta {
            let n = live.end();
            let from = cursor.advance(&live.keys, &live.origins, n);
            if warm {
                assert_eq!(
                    saved
                        .last()
                        .unwrap()
                        .compare(from, end, &live.keys, &live.origins),
                    [true, true]
                );
            } else {
                lengths.push(n);
            }
        } else {
            let step = live.snapshot();
            if warm {
                assert!(step.keys == saved[i].keys && step.origins == saved[i].origins);
            } else {
                record.push(step);
            }
        }
    }
    if !warm && delta {
        black_box(cursor.seal(&live.keys, &live.origins).unwrap());
        black_box(lengths);
    }
    black_box(record);
}

fn cpu() -> u64 {
    // SAFETY: the clock initializes the timespec on success.
    unsafe {
        let mut t = std::mem::MaybeUninit::uninit();
        assert_eq!(
            libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, t.as_mut_ptr()),
            0
        );
        let t = t.assume_init();
        t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
    }
}

fn main() {
    let csv = std::fs::read_to_string(std::env::args_os().nth(1).unwrap()).unwrap();
    let ends: Vec<_> = csv
        .lines()
        .skip(1)
        .filter_map(|s| {
            let a: Vec<_> = s.split(',').collect();
            (a[0] == "0" && a[8] == "guard").then(|| End {
                keys: a[4].parse().unwrap(),
                origins: a[5].parse().unwrap(),
            })
        })
        .collect();
    assert_eq!(ends.len(), 44);
    let n = ends.last().unwrap().keys;
    let src: Arc<str> = (0..n)
        .map(|i| format!("my v{i} = {i}\n"))
        .collect::<String>()
        .into();
    let header = Arc::new(scan_header(src.clone()));
    let tree = parse_file(src, header, Arc::new(SyntaxEnvironment::empty()));
    let nodes: Vec<_> = Node::new_root(tree.green().clone()).children().collect();
    assert_eq!(nodes.len(), n);
    let mut master = Live::default();
    let saved: Vec<_> = ends
        .iter()
        .map(|&end| {
            master.append(&nodes, end);
            master.snapshot()
        })
        .collect();
    println!("pair,warm,delta,repeats,thread_ns,elapsed_ns");
    for pair in 0..=3 {
        for warm in [false, true] {
            for delta in [pair % 2 == 0, pair % 2 != 0] {
                let repeats = 32;
                let t = Instant::now();
                let start = cpu();
                for _ in 0..repeats {
                    pass(&nodes, &ends, &saved, black_box(delta), black_box(warm));
                }
                let used = cpu() - start;
                let wall = t.elapsed().as_nanos();
                println!("{pair},{warm},{delta},{repeats},{used},{wall}");
            }
        }
    }
    // Empty transfers retain the version, as in the archive.
    master.keys.merge(&Keys::default());
}
