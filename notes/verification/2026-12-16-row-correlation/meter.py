"""Build a diagnostic probe using the existing temporary census worktree."""
from pathlib import Path
import sys

import build
import yumark_build


def instrument_relays(graph, original):
    # Diagnostic builds only. Reconstruct the previous count for comparison.
    def insert(file, marker, counters):
        path = graph / file
        original.setdefault(path, path.read_bytes())
        data = path.read_text()
        assert data.count(marker) == 1
        path.write_text(data.replace(marker, marker + "\n" + counters))

    insert("computation.rs", "self.through.mark(g.rows.len(), &mut stack);", """
        let r = &self.through;
        crate::census_probe::add(11, r.starts.keys().map(|&i| r.reached(i).len()).sum());
        crate::census_probe::add(12, r.starts.values().chain(r.next.values()).map(Vec::len).sum());""")
    insert("plans/batch.rs", "trace.push(j);", "crate::census_probe::add(13, 1);")
    insert("plans/batch.rs", "suffix = Some(head);", "crate::census_probe::add(14, 1);")


def measure(src, original):
    yumark_build.instrument(src, original)
    graph = src / (build.SCRIPT + "/rows/graph")
    relays = "struct Relays" in (graph / "computation.rs").read_text()
    path = src / "census_probe.rs"
    size = "constraints: [u64; 15]" if relays else "constraints: [u64; 12]"
    data = path.read_text().replace("constraints: [u64; 9]", size)
    assert size in data
    path.write_text(data + """
pub fn add(i: usize, n: usize) {
    CLOCK.with_borrow_mut(|c| if let Some(c) = c {
        c.report.constraints[i] += n as u64;
    });
}
""")
    path = graph / "project.rs"
    original.setdefault(path, path.read_bytes())
    marker = "env.correlate(self);"
    data = path.read_text()
    assert data.count(marker) == 2
    counters = """
        crate::census_probe::add(9, self.rows.len());
        crate::census_probe::add(10, self.calls.len());
"""
    if relays:
        instrument_relays(graph, original)
    else:
        counters += "crate::census_probe::add(11, env.through.values().map(Vec::len).sum::<usize>());"
    path.write_text(data.replace(marker, marker + counters))
    path = src.parent / "examples/census_time.rs"
    path.write_text("""use yu_core::{census_probe, effect::nominal::syntax::Prelude};
fn main() {
    for file in std::env::args().skip(1) {
        let src = std::fs::read_to_string(&file).unwrap().into();
        let prelude = Prelude::standard().unwrap();
        census_probe::start();
        let (_, types) = prelude.inspect_at(src, Some(std::path::Path::new(&file))).unwrap();
        let stats = census_probe::stop();
        println!("{} {}", file, serde_json::to_string(&stats).unwrap());
        assert_eq!(types.len(), 2);
    }
}
""")


if __name__ == "__main__":
    out = Path(sys.argv[2]).resolve()
    out.mkdir(exist_ok=True, parents=True)
    build.build(sys.argv[1], out / "target", out / "meter", instrument_source=measure)
