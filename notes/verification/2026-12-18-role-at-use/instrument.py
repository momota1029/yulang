"""Reuse the census clock on both revisions, including the receiver probe count."""
from pathlib import Path
import sys

import build


def instrument(src, original):
    def write(path, text):
        if path not in original:
            original[path] = path.read_bytes() if path.exists() else None
        path.write_text(text)

    def after(name, marker, statement):
        path = src / (name + ".rs")
        text = path.read_text()
        if text.count(marker) != 1:
            raise ValueError((path, marker))
        write(path, text.replace(marker, marker + "\n" + statement))

    rows = build.SCRIPT + "/rows/"

    def timer(name, marker, phase):
        after(rows + name, marker, f"let _phase=crate::census_probe::enter(crate::census_probe::Phase::{phase});")

    write(src / "census_probe.rs", (build.HERE / "probe.rs").read_text())
    write(src.parent / "examples/census_time.rs", (build.HERE / "runner.rs").read_text())
    after("lib", "pub mod effect;", "pub mod census_probe;")
    timer("source", "prefix: Option<stored::Prefix>,\n    ) -> Check<()> {", "General")
    timer("source", "lexical: Option<&local::Scope>,\n) -> Option<Check<Vec<Scheme>>> {", "General")
    timer("source/methods", "helpers: Option<&Preview>,\n    ) -> Check<(Graph, Vec<Id>, Id, Id)> {", "General")
    timer("source/handler", "mut dots: Vec<Dot>,\n    schedule: &mut Schedule,\n) -> Option<bool> {", "Ordered")
    timer("defaults", "pub fn solve(&mut self) -> Option<bool> {", "Open")
    after(rows + "source/handler", "let mut solved = g.probe();", "crate::census_probe::count(0);")


if __name__ == "__main__":
    directory = Path(sys.argv[1]).resolve()
    for name, revision in [("base", "f761f565ba"), ("candidate", "c088c33837")]:
        build.build(revision, directory / "probe-target", directory / name, instrument_source=instrument)
