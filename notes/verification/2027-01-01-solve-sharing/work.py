"""Count full checks in an otherwise unmodified disposable archive."""

import runpy
import sys
from pathlib import Path


def stages(script, insert, step):
    rows = script / "rows"
    graph = rows / "graph"
    insert(graph / "envelope.rs", "fn build(g: &Graph) -> Option<Self> {",
           step("models", "g.work_ports()"))
    insert(rows / "graph.rs", "fn default_prefix(&self) -> Option<ShapeWork> {",
           step("prefix_queries", "self.work_ports()"))
    insert(rows / "shape.rs", "fn prefix(mut self, edges: &VecDeque<(Id, Id)>) -> Option<Prefix> {",
           step("prefixes", "edges.len()"))
    wave = graph / "write_wave.rs"
    if wave.is_file():
        insert(wave, "let text = Bound::scalar(Base::Str);", step("write_tests"), True)
        insert(graph / "width/reads.rs", "                visit();", step("read_visits"))
    else:
        insert(rows / "graph.rs", "writes.retain(|&(center, index, rhs, old, _)| {",
               step("write_tests"))
        insert(graph / "width.rs", "                if i != source {", step("read_visits"), True)
    shape = rows / "shape.rs"
    if "fn ranked_prefix" in shape.read_text():
        insert(shape, "let first = self.ranked_prefix()?;", step("ranked", "first"))
        insert(shape, "let mut marks = vec![Mark::New; heads.len()];",
               step("marks", "heads.len()"), True)
    support = graph / "envelope/support.rs"
    if "struct ReceiverCut" in support.read_text():
        insert(support, "let result = g.solve_inner(Some(&mut plan));",
               step("handoffs", "g.work_ports()"), True)


if __name__ == "__main__":
    main = Path(__file__).resolve().parents[1] / "2026-12-31-main-inference/work.py"
    runpy.run_path(str(main))["prepare"](Path(sys.argv[1]), stages)
