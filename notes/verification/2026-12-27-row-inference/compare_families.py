"""Compare the extracted container passes on all directed three-port graphs."""
from pathlib import Path
import subprocess
import sys

old, new, build = (Path(p).resolve() for p in sys.argv[1:])
root = Path("crates/yu-core/src")
script = root / "effect/nominal/syntax/script"
containers = (new / script / "arrays.rs").read_text()
variants = containers[containers.index("#[derive"):containers.index("#[test]")]


def method(tree):
    source = (tree / script / "rows/graph/arrays.rs").read_text()
    body = source[source.index("    pub(super) fn resolve_families("):]
    return body[:body.index("\n}")]


body = r"""
#![allow(dead_code)]
mod interval {
    #[path = "VARIANCE"]
    pub mod variance;
}
mod recursive {
    pub mod graph {
        #[path = "EDGES"]
        pub mod edges;
    }
}
mod check {
    type PortMap<V> = rustc_hash::FxHashMap<Id, V>;
    type PortSet = rustc_hash::FxHashSet<Id>;
    type Id = usize;
    CONTAINERS
    #[derive(Clone, Copy)]
    struct Arrow { input: Id }
    #[derive(Clone, Default)]
    struct Port { arrow: Option<Arrow>, array_required: bool }
    #[derive(Clone, Default)]
    struct Graph {
        ports: Vec<Port>,
        containers: PortMap<Container>,
        sequence_consumers: PortSet,
    }
    impl Graph {
        OLD
        NEW
    }
    pub fn run() {
        use Container::*;
        let kinds = [None, Some(List), Some(Array), Some(Literal), Some(Vector), Some(Matrix)];
        let edges = [(0,1), (1,0), (0,2), (2,0), (1,2), (2,1)];
        let mut counts = [0, 0];
        for seed in 0..216 {
            for mask in 0..64 {
                let links: Vec<_> = edges.iter().enumerate()
                    .filter_map(|(bit, &edge)| (mask & (1 << bit) != 0).then_some(edge)).collect();
                for flags in 0..64 {
                    let mut g = Graph::default();
                    for i in 0..3 {
                        if let Some(head) = kinds[seed / 6usize.pow(i as u32) % 6] {
                            g.containers.insert(i, head);
                        }
                        if flags & (1 << i) != 0 { g.sequence_consumers.insert(i); }
                        g.ports.push(Port::default());
                    }
                    for i in 0..3 {
                        if flags & (8 << i) != 0 {
                            g.ports.push(Port { arrow: Some(Arrow { input: i }), array_required: false });
                        }
                    }
                    let mut prev = g.clone();
                    let a = prev.baseline(links.clone());
                    let b = g.resolve_families(links.clone());
                    assert_eq!(a, b, "{seed} {mask} {flags}");
                    counts[a as usize] += 1;
                    if a {
                        assert_eq!(prev.containers, g.containers, "{seed} {mask} {flags}");
                        for (p, q) in prev.ports.iter().zip(&g.ports) {
                            assert_eq!(p.array_required, q.array_required, "{seed} {mask} {flags}");
                        }
                    }
                }
            }
        }
        println!("rejected={}, accepted={}", counts[0], counts[1]);
    }
}
fn main() { check::run(); }
"""
body = body.replace("VARIANCE", str(new / root / "interval/variance.rs"))
body = body.replace("EDGES", str(new / root / "recursive/graph/edges.rs"))
body = body.replace("CONTAINERS", variants)
body = body.replace("OLD", method(old).replace("fn resolve_families(", "fn baseline("))
src = build / "families.rs"
src.write_text(body.replace("NEW", method(new)))
args = ["rustc", "--edition=2024", "-C", "opt-level=2", str(src), "-o", str(src.with_suffix(""))]
for name in ("rustc_hash", "smallvec"):
    lib = sorted((build / "target-before/release/build").rglob(f"lib{name}-*.rlib"))[0]
    args.extend(["-L", f"dependency={lib.parent}", "--extern", f"{name}={lib}"])
subprocess.run(args, check=True)
subprocess.run([src.with_suffix("")], check=True)
