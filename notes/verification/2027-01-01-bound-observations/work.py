"""Measure candidate sets on a disposable archive. No timers in the solver."""

import runpy
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def stages(script, insert, step):
    runpy.run_path(str(ROOT / "2027-01-01-solve-sharing/work.py"))["stages"](script, insert, step)
    rows = script / "rows"
    graph = rows / "graph.rs"
    indexed = (rows / "graph/bound_support.rs").is_file()
    caps = "self.capped_ports().count()" if indexed else "self.ports.len()"
    annotations = ("self.bound_support.annotations(self.ports.len()).count()"
                   if indexed else "self.ports.len()")
    insert(graph, "fn check_bounds(&mut self) -> Option<bool> {",
           step("bound_candidates", caps))
    insert(graph, "self.trace_demands();\n        }", step("annotation_candidates", annotations))
    insert(rows / "graph/upper.rs", "fn start_upper<const RESUME: bool>(&mut self) -> UpperDelta {",
           step("upper_candidates", caps))
    defaults = rows / "defaults.rs"
    if "CutOrigin::Decision" in defaults.read_text():
        # The receiver enters solve_from directly. Move the original
        # counter to the common entry rather than counting wrappers.
        source = defaults.read_text()
        counter = source.split("pub fn solve(&mut self) -> Option<bool> {\n")[1].splitlines()[0]
        assert counter.startswith("crate::inference_work(") and source.count(counter) == 1
        defaults.write_text(source.replace(counter + "\n", ""))
        insert(defaults, "fn solve_from(&mut self, parent: Option<&mut Graph>) -> Option<bool> {", counter)
        insert(defaults, "return outcome;", step("committed", "self.work_ports()"), True)
        insert(defaults, "open = std::mem::replace(self, parent.decision_probe());",
               step("restored", "self.work_ports()"))


if __name__ == "__main__":
    runpy.run_path(str(ROOT / "2026-12-31-main-inference/work.py"))["prepare"](
        Path(sys.argv[1]), stages)
