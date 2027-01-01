"""Count work on the ordinary inference path in a disposable source archive."""
from pathlib import Path
import runpy
import sys

tree = Path(sys.argv[1])
if any((p / ".git").exists() for p in (tree.resolve(), *tree.resolve().parents)):
    raise RuntimeError("use a disposable git archive outside all worktrees")

# Adapt the earlier instrumenter's empty-wave anchor, then restore it.
wave = tree / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph/lists/elements.rs"
old = "!products && !self.ports.iter().any(|p| p.lower != Bound::NEVER)"
new = "!products && !self.positive_ports().any(|(_, p)| p.lower != Bound::NEVER)"
assert wave.read_text().count(new) == 1
wave.write_text(wave.read_text().replace(new, old))


def measure(script, insert, step):
    wave.write_text(wave.read_text().replace(old, new))
    rows = script / "rows.rs"
    graph = script / "rows/graph.rs"
    project = script / "rows/graph/project.rs"
    insert(script / "rows/source.rs",
           "for &f in fs {\n        let mut params = LexicalPorts::new();",
           step("component", "f.params.len()"))
    insert(rows, "suspended.record(component, group, schedule, self.missed_slot.get());",
           "if matches!(schedule.blocker, retry::Missing::Blocked(_)) {" + step("blocked") + "}")
    early = step("early", "group[*owner].params.len()")
    if "head_demand::missing" in rows.read_text():
        insert(rows, "schedule.defer(*owner, Rc::as_ptr(&group[target]));", early)
    insert(graph, "pub fn port(&mut self) -> Id {", step("ports"))
    insert(graph, "pub fn row(&mut self) -> Id {", step("effects"))
    insert(rows, "let mut instance = Instance {\n            arithmetic: &self.arithmetic,",
           step("opened"), True)
    insert(rows, "fn open(&mut self, g: &mut Graph, ty: &Ty, pos: bool) -> Id {",
           step("instance"))
    read = step("structural")
    edges = step("traversal", "g.before[k].len()")
    if "mod products;" not in project.read_text():
        insert(project, "} else if !g.product_bounds.is_empty() {", read)
        insert(project, "if let Some(ids) = g.product_bounds.get(&k) {", edges, True)
    else:
        products = project.parent / "project/products.rs"
        insert(products, "pub(super) fn read(&mut self, g: &Graph, root: Id) -> Vec<Id> {", read)
        insert(products, "if let Some(ids) = g.product_bounds.get(&k) {", edges, True)
        insert(products, "if !g.product_bounds.contains_key(&k) {", edges, True)


runpy.run_path("notes/verification/2026-12-31-main-inference/work.py")["prepare"](tree, measure)
