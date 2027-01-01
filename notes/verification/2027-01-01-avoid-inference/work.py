"""Measure closures and calls in a disposable archive, with test replay disabled."""
from pathlib import Path
import runpy
import sys

tree = Path(sys.argv[1])
base = runpy.run_path("notes/verification/2026-12-31-main-inference/work.py")


def measure(script, insert, step):
    wave.write_text(wave.read_text().replace(old, new))
    rows = script / "rows"
    graph = rows / "graph"
    insert(graph / "direct.rs", "let index = self.direct.stages.len();", step("direct"))
    insert(rows / "stored.rs", "let pure = graph.row();", step("local", "self.arguments.len()"))
    insert(rows / "graph.rs", "pub fn port(&mut self) -> Id {", step("ports"))
    insert(script / "rows.rs", "let exposure = self.projection_witness(site);",
           step("open", "direct"))
    insert(rows / "opening_program.rs", "let mut stack = SmallVec::<[Id; 8]>::new();",
           step("interpreter", "self.code.len()"))
    insert(graph / "upper.rs", "while let Some(i) = work.pop() {",
           step("ordered", "self.before[i].len()"))
    insert(graph / "upper.rs", "self.ports[j].upper = merged;", step("write"))
    symbolic = rows / "source/symbolic.rs"
    if symbolic.exists():
        insert(rows / "source/immediate_rows.rs", "let value = match chain {", step("immediate"), True)
        insert(symbolic, "let mut body = Body::default();", step("closed_attempt"))
        insert(symbolic, "let mut body = Body {", step("body_attempt"), True)
        insert(symbolic, "let mut ids = SmallVec::<[Id; 4]>::with_capacity(self.terms.len());",
               step("substituted", "self.calls.len()"))
    width = graph / "width.rs"
    emit = step("emit_fields", "shape.len()")
    insert(width, "let mut items = shape.clone();", emit)
    insert(width, "let mut positions = supplied.iter();", step("scan_fields", "target.len()"))
    cut = graph / "width/cut.rs"
    if cut.exists():
        insert(cut, "let mut wider = shape.clone();", emit.replace("shape.len()", "shape.len() - width"))
        insert(cut, "self.omitted += width;", step("reuse", "width"))
        plan = "fn discover(g: &Graph, shapes: &shape::Classes) -> Self {"
        if plan not in cut.read_text():
            plan = "let mut links = vec![Links::EMPTY; shapes.len()];"
        insert(cut, plan, step("plan", "shapes.len()"))
    if "fn relay_requirements(" in width.read_text():
        insert(symbolic, "let size = n + self.terms.len();", step("signature", "self.calls.len()"))
        insert(width, "let Some(preds) = self.before.get(&id) else {",
               step("forest", "self.before.get(&id).map_or(0, |v| v.len())"), True)
        insert(width, "let keys = g.required[&source].clone();", step("collision", "keys.iter().count()"))
        insert(width, "if g.shadows(source, key) {", step("field"), True)
        insert(width, "if insert_required(g, p, key, &keys) {", step("field_more"), True)
        insert(width, "entry.insert(keys.clone());", step("share", "keys.iter().count()"))
        insert(width, "g.required.insert(id, keys);", step("index", "keys.iter().count()"), True)
    else:
        insert(width, "let required = g.required.get_mut(&p).unwrap();", step("field"))
        insert(width, "slot.insert(Required::default());", step("installed"))
    if (rows / "matched.rs").exists():
        insert(rows / "matched.rs", "pub(super) fn read(scheme: &Scheme) -> Option<Self> {",
               step("consider"))
        insert(rows / "matched.rs", "Some(Self {", step("definition", "inputs.len()"), True)
        insert(rows / "matched.rs", "pub(super) fn link(&self, g: &mut Graph, frame: Frame<'_>) -> CallTarget {",
               step("span", "self.inputs.len()") + step("span_links", "self.sources.len()"))
        insert(rows / "matched.rs", "let mut entries = SmallVec::<[(Id, Id); 4]>::new();",
               step("matched", "self.inputs.len()") + step("links", "self.sources.len()"))
        insert(graph / "frontier.rs", "let mut raw = false;", step("queries", "self.ports.len()"))
        insert(graph / "frontier.rs", "if raw {", step("raw"))
        insert(graph / "frontier.rs", "while let Some(i) = pending.take() {",
               step("set", "self.before[i].len()"))
        insert(graph / "frontier.rs", "self.ports[j].upper = merged;", step("set_write"))


if any((p / ".git").exists() for p in (tree.resolve(), *tree.resolve().parents)):
    raise RuntimeError("use a disposable archive")
wave = tree / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph/lists/elements.rs"
old = "!products && !self.ports.iter().any(|p| p.lower != Bound::NEVER)"
new = "!products && !self.positive_ports().any(|(_, p)| p.lower != Bound::NEVER)"
assert wave.read_text().count(new) == 1
wave.write_text(wave.read_text().replace(new, old))
base["prepare"](tree, measure)
