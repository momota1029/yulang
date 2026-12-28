//! One build for all four readers. Include construction of the roots in
//! the measurement, dropping them and checking reconstructed text outside.
use rowan::GreenNode;
use std::{fs, hint::black_box, path::Path, time::Instant};

mod before;
mod direct;
mod room;
mod slice;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

type Read = fn(&str, &[u8]) -> GreenNode;
const VARIANTS: [(&str, Read); 4] = [
    ("before", before::restore),
    ("slice", slice::restore),
    ("room", room::restore),
    ("direct", direct::restore),
];

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap();
    let source = args.next().unwrap();
    let images = args.next().unwrap();
    let items: Vec<_> = include_str!("../files.tsv")
        .lines()
        .map(|line| {
            let (key, file) = line.split_once('\t').unwrap();
            let text = fs::read_to_string(Path::new(&source).join(file)).unwrap();
            let image = fs::read(Path::new(&images).join(format!("{key}.cst"))).unwrap();
            (file, text, image)
        })
        .collect();
    let restore = |f: Read| items.iter().map(|(_, s, b)| f(s, b)).collect::<Vec<_>>();
    if mode == "check" {
        for (name, text, bytes) in &items {
            let reference = before::restore(text, bytes);
            assert!(reference.to_string() == *text, "{name}");
            for (v, f) in &VARIANTS[1..] {
                assert!(f(text, bytes) == reference, "{name} {v}");
            }
        }
        println!("{} checked", items.len());
    } else if mode == "time" {
        println!("sample,position,variant,ns");
        for (i, order) in [
            [0, 1, 2, 3],
            [0, 1, 3, 2],
            [1, 2, 0, 3],
            [2, 3, 1, 0],
            [3, 0, 2, 1],
        ]
        .iter()
        .enumerate()
        {
            for (j, &index) in order.iter().enumerate() {
                let (v, f) = VARIANTS[index];
                let start = Instant::now();
                let result = black_box(restore(f));
                let ns = start.elapsed().as_nanos();
                drop(result);
                println!("{i},{j},{v},{ns}");
            }
        }
    } else {
        let (_, f) = VARIANTS.iter().find(|pair| pair.0 == mode).unwrap();
        black_box(restore(*f));
    }
}
