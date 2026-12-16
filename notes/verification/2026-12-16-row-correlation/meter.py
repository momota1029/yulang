"""Build a diagnostic probe using the existing temporary census worktree."""
from pathlib import Path
import sys

import build
import yumark_build


def measure(src, original):
    yumark_build.instrument(src, original)
    path = src / "census_probe.rs"
    data = path.read_text().replace("constraints: [u64; 9]", "constraints: [u64; 12]")
    assert "constraints: [u64; 12]" in data
    path.write_text(data + """
pub fn add(i: usize, n: usize) {
    CLOCK.with_borrow_mut(|c| if let Some(c) = c {
        c.report.constraints[i] += n as u64;
    });
}
""")
    path = src / (build.SCRIPT + "/rows/graph/project.rs")
    original.setdefault(path, path.read_bytes())
    marker = "env.correlate(self);"
    data = path.read_text()
    assert data.count(marker) == 2
    path.write_text(data.replace(marker, marker + """
        crate::census_probe::add(9, self.rows.len());
        crate::census_probe::add(10, self.calls.len());
        crate::census_probe::add(11, env.through.values().map(|v| v.len()).sum::<usize>());"""))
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
