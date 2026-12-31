"""Extend the main-inference counters on a disposable source archive."""

import runpy
import sys
from pathlib import Path


def stages(script, insert, step):
    rows = script / "rows"
    graph = rows / "graph"
    project = graph / "project.rs"
    rep = graph / "representations"
    insert(rows / "graph.rs", "pub fn port(&mut self) -> Id {", step("ports"))
    insert(rows / "graph.rs", "pub fn row(&mut self) -> Id {", step("rows"))
    insert(
        project,
        "pub(super) fn row(&self, g: &Graph, row: Id) -> Vec<Atom> {",
        step("queries"),
    )
    insert(
        project,
        "let mut region = self.walk.borrow_mut().region(g, g.row_root(row));",
        step("regions", "region.len()"),
    )
    insert(
        rep / "packed.rs",
        "let mut table = vec![Flags::default(); after.len()];",
        step("propagate", "after.len()") + step("edges", "after.edges.len()"),
    )
    insert(
        rep / "arguments.rs",
        "let mut ports = vec![Flags::default(); after.len()];",
        step("receive", "after.len()"),
    )
    insert(
        graph / "representations.rs",
        "local.representations = Some(Rc::new(Instance {",
        step("instances", "s.cache.after.len()"),
        True,
    )
    symbolic = rep / "symbolic.rs"
    if symbolic.is_file():
        insert(symbolic, "if live.is_empty() {", step("absorbed", "after.len()"))
        insert(
            symbolic,
            "let basis = self.basis.get_or_init(|| {",
            step("basis", "after.len()"),
        )
        insert(
            symbolic,
            "Some(Incoming::Named(basis.clone(), values))",
            step("named", "after.len()"),
            True,
        )
        insert(project, "if let Some(atoms) = self.direct_row(g, row) {", step("direct", "atoms.len()"))


if __name__ == "__main__":
    main = Path(__file__).resolve().parents[1] / "2026-12-31-main-inference" / "work.py"
    runpy.run_path(str(main))["prepare"](Path(sys.argv[1]), stages)
