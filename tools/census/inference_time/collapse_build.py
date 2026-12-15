"""Instrument the production SCC contraction only in a disposable census build."""
from pathlib import Path
import argparse

import build


def instrument(src, original):
    build.instrument(src, original)
    path = src / (build.SCRIPT + "/rows/graph/project.rs")
    text = path.read_text()
    original[path] = path.read_bytes()
    for marker, replacement in [
        ("fn collapse(edges: &mut [Vec<Id>], seeded: &[bool]) -> Vec<Id> {",
         """fn collapse(kind: &str, edges: &mut [Vec<Id>], seeded: &[bool]) -> Vec<Id> {
    let before = edges.to_vec();"""),
        ("    roots\n}", '''    eprintln!("SCC {kind} [{before:?},{seeded:?},{roots:?},{edges:?}]");
    roots
}'''),
        ("collapse(&mut edges, &values)", 'collapse("value", &mut edges, &values)'),
        ("collapse(&mut self.rows, &tails)", 'collapse("row", &mut self.rows, &tails)'),
    ]:
        if text.count(marker) != 1:
            raise ValueError(marker)
        text = text.replace(marker, replacement)
    path.write_text(text)
    runner = src.parent / "examples/census_time.rs"
    text = runner.read_text()
    marker = "let path = Path::new(&file);"
    if text.count(marker) != 1:
        raise ValueError(marker)
    runner.write_text(text.replace(marker, marker + '\n        eprintln!("FILE {file}");'))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--target", type=Path)
    parser.add_argument("--rev", default="HEAD")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    build.build(args.rev, (args.target or out / "build").resolve(), out / "contraction",
                instrument_source=instrument)
