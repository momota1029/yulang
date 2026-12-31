"""Instrument one *untracked git archive* for deterministic work counts.

The Rust entry runs a full check on each file. It uses ordinary production
code without cfg(test) shadow probes. No clocks or sampled timings.
"""

import argparse
import csv
import sys
from pathlib import Path


def prepare(tree: Path, extra=None):
    if any((p / ".git").exists() for p in (tree.resolve(), *tree.resolve().parents)):
        raise RuntimeError("use a disposable git archive outside all worktrees")
    root = tree / "crates/yu-core"
    main = root / "examples/inference_work.rs"
    if main.exists():
        raise FileExistsError(main)
    script = root / "src/effect/nominal/syntax/script"
    rows = script / "rows"
    kinds = []

    def insert(path, key, statement, before=False):
        s = path.read_text()
        if s.count(key) != 1:
            raise ValueError(f"{path}: {key!r}")
        s = s.replace(key, statement + "\n" + key if before else key + "\n" + statement)
        path.write_text(s)

    def step(name, units="1"):
        kinds.append(name)
        return f"crate::inference_work({len(kinds) - 1}, {units});"

    graph = rows / "graph.rs"
    with graph.open("a") as f:
        f.write("""
impl Graph {
    pub(super) fn work_ports(&self) -> usize { self.ports.len() }
}
""")
    handler = rows / "source/handler.rs"
    insert(handler, "g.plan_constructions(d, None);", step("bodies", "g.work_ports()"))
    insert(
        handler,
        "let mut solved = g.decision_probe();",
        step("decisions", "g.work_ports()"),
        True,
    )
    insert(
        rows / "graph/sites.rs",
        "fn snapshot(&mut self) -> Self {",
        step("snapshots", "self.ports.len()"),
    )
    insert(
        rows / "defaults.rs",
        "pub fn solve(&mut self) -> Option<bool> {",
        step("solves", "self.work_ports()"),
    )
    insert(
        graph,
        "fn check_bounds(&mut self) -> Option<bool> {",
        step("checks", "self.ports.len()"),
    )
    insert(
        rows / "graph/upper.rs",
        "fn start_upper<const RESUME: bool>(&mut self) -> UpperDelta {",
        step("sweeps", "self.ports.len()"),
    )
    shape = rows / "shape.rs"
    # Both implementations create one Vec<Shape> here. The old one has
    # a slot per value port. The new one reserves space per constructor.
    insert(
        shape,
        "let mut install = |i: Id, head| {",
        step("headers", "shape.capacity()"),
        True,
    )
    insert(
        shape,
        "fn acyclic(&self) -> Option<()> {",
        step("cycle_slots", "self.shape.len()"),
    )
    insert(
        script / "apply/dag.rs",
        "let Some(input) = Input::bind(self, f, &local) else {",
        step("calls"),
        True,
    )
    insert(
        script / "apply.rs",
        "let pending = match self.scalar_call(f, &mut local) {",
        step("scalar_tries"),
        True,
    )
    insert(
        script / "apply.rs",
        "self.function_numbers(f, &mut local);",
        step("expanded"),
        True,
    )
    # These events only exist in revisions with the respective rule.
    cuts = rows / "graph/default_shapes.rs"
    if (rows / "graph/default_shapes/observers.rs").is_file():
        insert(
            cuts,
            "if cut.leaves && same_width && self.product_bounds.is_empty() {",
            step("leaf_cuts", "self.ports.len()"),
        )
        insert(
            cuts,
            ("self.replay_defaults(origin.base(), initial, &mut targets);"
             if "enum CutOrigin" in cuts.read_text()
             else "self.replay_defaults(base, initial, &mut targets);"),
            step("combined_trials", "self.ports.len()"),
        )
        insert(
            cuts,
            "if self.finish_values() == Some(true) {",
            step("combined", "self.ports.len()"),
        )
    elements = rows / "graph/lists/elements.rs"
    if elements.is_file():
        insert(
            elements,
            "fn scalar_wave(&mut self) -> Option<bool> {",
            step("waves", "self.elements.len()"),
        )
        insert(
            elements,
            "if !products && !self.ports.iter().any(|p| p.lower != Bound::NEVER) {",
            step("empty", "self.elements.len()"),
        )
        insert(elements, "if silent {", step("silent", "self.elements.len()"))
        insert(
            elements,
            "let inputs = self.element_inputs();",
            step("pending", "self.elements.len()"),
        )
    if extra:
        extra(script, insert, step)
    k = len(kinds)
    with (root / "src/lib.rs").open("a") as f:
        f.write(
            """
type Work = [(usize,usize); KINDS];
thread_local! {
    static WORK: std::cell::Cell<Work> = const { std::cell::Cell::new([(0,0); KINDS]) };
}
pub(crate) fn inference_work(i: usize, n: usize) {
    WORK.with(|c| {
        let mut data = c.get();
        data[i].0 += 1;
        data[i].1 += n;
        c.set(data)
    });
}
pub fn take_inference_work() -> Work { WORK.replace([(0,0); KINDS]) }
""".replace("KINDS", str(k))
        )
    main.write_text(
        """
use std::{env,fs,path::PathBuf};
use yu_core::{take_inference_work, effect::nominal::syntax::Prelude};
fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case,stage,events,units");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        take_inference_work();
        lib.check_at(text.into(),Some(&path),false).unwrap();
        let counts = take_inference_work();
        for (stage,(events,units)) in STAGES.into_iter().zip(counts) {
            println!("{},{stage},{events},{units}",path.file_stem().unwrap().to_str().unwrap());
        }
    }
}
""".replace("STAGES", str(kinds).replace("'", '"'))
    )


def totals(path, case):
    out = {}
    rows = set()
    with path.open() as f:
        for row in csv.DictReader(f):
            if case is not None and row["case"] != case:
                continue
            name = row["stage"]
            key = (row["case"], name)
            if key in rows:
                sys.exit(f"duplicate record {key} in {path}")
            rows.add(key)
            n, k = out.get(name, (0, 0))
            out[name] = n + int(row["events"]), k + int(row["units"])
    cases = {key[0] for key in rows}
    if len(rows) != len(cases) * len(out):
        sys.exit(f"incomplete data in {path}")
    return out, cases


def compare(before, after, case):
    (a, left), (b, right) = totals(before, case), totals(after, case)
    if not a or left != right or not a.keys() <= b.keys():
        sys.exit("missing data")
    for k in a:
        print(f"| {k} | {a[k][0]:,} | {b[k][0]:,} | {a[k][1]:,} | {b[k][1]:,} |")
    for k in b:
        if k not in a:
            print(f"| {k} | — | {b[k][0]:,} | — | {b[k][1]:,} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    build = commands.add_parser("prepare")
    build.add_argument("tree", type=Path)
    report = commands.add_parser("compare")
    report.add_argument("before", type=Path)
    report.add_argument("after", type=Path)
    report.add_argument("--case")
    args = parser.parse_args()
    if hasattr(args, "tree"):
        prepare(args.tree)
    else:
        compare(args.before, args.after, args.case)
