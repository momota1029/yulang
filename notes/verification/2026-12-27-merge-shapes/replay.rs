//! Isolated product merges. Build via replay.py, which includes the selected source files.
#![allow(dead_code)]
use std::hint::black_box;
use std::io::{self, BufRead, Write};
use std::time::Instant;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

// Only product heads are constructed. Graph aliases and unused heads are local.
mod rows {
    pub(super) mod graph {
        pub type Id = usize;
        pub type PortMap<V> = std::collections::BTreeMap<Id, V>;
        pub struct Arrow {
            pub input: Id,
            pub output: Id,
        }
    }
    #[derive(Clone)]
    pub struct Head {
        pub owner: usize,
    }
    const TREE_LIMIT: usize = 4096;
    use product::Product;
    mod product {
        use super::graph::Id;
        use std::collections::BTreeMap;
        include!("product.rs");
        mod ports {
            include!("ports.rs");
        }
        pub(super) use ports::FieldPorts;
    }
    pub(super) mod shape {
        include!("shape.rs");

        use product::{Field, FieldPorts};
        fn decode(side: &str, top: &mut [bool]) -> (FieldPorts, Option<FieldPorts>) {
            let mut parts = side.split_whitespace();
            let shared = parts.next().unwrap() == "S";
            let mut map = Product::new();
            for item in parts {
                let mut field = item.split(':');
                let id: usize = field.next().unwrap().parse().unwrap();
                if field.next().unwrap() == "1" {
                    top[id] = true;
                }
                let name = field.next().unwrap();
                let key = if let Some(i) = name.strip_prefix('i') {
                    Field::Index(i.parse().unwrap())
                } else {
                    Field::Name(
                        String::from_utf8(
                            name.as_bytes()[1..]
                                .chunks_exact(2)
                                .map(|b| {
                                    u8::from_str_radix(std::str::from_utf8(b).unwrap(), 16).unwrap()
                                })
                                .collect(),
                        )
                        .unwrap(),
                    )
                };
                assert!(map.insert(key, id).is_none());
            }
            let map = FieldPorts::from(map);
            let other = shared.then(|| map.clone());
            (map, other)
        }

        pub struct Case {
            classes: Classes,
            _owners: [Option<FieldPorts>; 2],
            result: Option<()>,
        }
        impl Case {
            pub fn read(line: &str) -> Case {
                let (len, rest) = line
                    .strip_prefix("SHAPES ")
                    .unwrap()
                    .split_once(' ')
                    .unwrap();
                let mut top = vec![false; len.parse().unwrap()];
                let (a, b) = rest.split_once('|').unwrap();
                let (l, x) = decode(a, &mut top);
                let (r, y) = decode(b, &mut top);
                let mut classes = Classes::new(
                    [None, None].into_iter(),
                    &PortMap::from([(0, l), (1, r)]),
                    &PortMap::new(),
                    &PortMap::new(),
                );
                classes.top = top;
                Case {
                    classes,
                    _owners: [x, y],
                    result: None,
                }
            }
            pub fn run(&mut self, output: &mut VecDeque<(Id, Id)>) {
                self.result = self.classes.merge(0, 1, output);
            }
            pub fn result(&self) -> String {
                format!("{:?} {:?}", self.result, self.classes.product(0))
            }
        }
    }
}

fn main() {
    use rows::shape::Case;
    let mut args = std::env::args().skip(1);
    let input = std::fs::read_to_string(args.next().unwrap()).unwrap();
    let output = args.next().unwrap();
    for (n, line) in io::stdin().lock().lines().enumerate() {
        let line = line.unwrap();
        let mut cases = input.lines().map(Case::read).collect::<Vec<_>>();
        let mut work = std::collections::VecDeque::with_capacity(input.len());
        let start = Instant::now();
        for case in black_box(&mut cases) {
            case.run(&mut work);
        }
        let dt = start.elapsed().as_nanos();
        black_box((&work, &cases));
        if n == 0 {
            let mut out = io::BufWriter::new(std::fs::File::create(&output).unwrap());
            for case in &cases {
                writeln!(out, "{}", case.result()).unwrap();
            }
            writeln!(out, "{work:?}").unwrap();
            out.flush().unwrap();
        }
        println!("{line} {dt}");
    }
}
