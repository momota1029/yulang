"""Add immutable issuance numbers and solve observations to the port survey."""

import runpy
import sys
from pathlib import Path


def install(tree):
    base = tree / "notes/verification/2027-01-01-symbolic-values/profile"
    # Reuse the track_caller wrappers, opening IDs and check_at harness.
    # The original installer also verifies this is an unpacked archive.
    edits = runpy.run_path(str(base / "instrument.py"))["instrument"](tree)
    rows = tree / "crates/yu-core/src/effect/nominal/syntax/script/rows"
    graph = rows / "graph.rs"

    def change(path, old, new):
        text = edits.get(path, path.read_text())
        if text.count(old) != 1 or old.count("\n") != new.count("\n"):
            raise ValueError(f"unexpected anchor {old!r} in {path}")
        edits[path] = text.replace(old, new)

    change(graph, "struct Port {", "struct Port { survey_id: usize,")
    change(graph, 'eprintln!("P {}",std::panic::Location::caller());',
           "let survey_id = survey::issued(std::panic::Location::caller());")
    change(graph, "self.ports.push(Port::default());",
           "self.ports.push(Port { survey_id, ..Port::default() });")
    edits[graph] += "\nmod survey;\n"
    edits[rows / "graph/survey.rs"] = Path(__file__).with_name("survey.rs").read_text()

    for path, signature, stage in [
        (rows / "defaults.rs", "pub fn solve(&mut self) -> Option<bool> {", "solve"),
        (graph, "fn check_bounds(&mut self) -> Option<bool> {", "bounds"),
    ]:
        change(path, signature, signature + f' self.survey("{stage}");')

    rep = rows / "graph/representations.rs"
    edits[rep] = rep.read_text() + """
impl Sites {
    pub(super) fn survey_ports(&self) -> impl Iterator<Item = Id> + '_ {
        self.occurrences.iter().map(|(k, _)| k.port())
            .chain(self.links.iter().flat_map(|(_, l)| l.names.iter().map(|&(i, _)| i)))
    }
}
"""
    for path, text in edits.items():
        path.write_text(text)


if __name__ == "__main__":
    install(Path(sys.argv[1]).resolve(strict=True))
