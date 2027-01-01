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

    direct = script / "rows/graph/direct.rs"
    insert(direct, "let index = self.direct.stages.len();", step("direct"))
    spine = step("spine")
    gap = step("projection", "count")
    if "type Stage = Arrow<CallTarget>" in direct.read_text():
        insert(direct, "let a = a.into();", "if matches!(a.output, CallTarget::Direct(_)) {" + spine + "}")
    if "self.direct.projection =" in direct.read_text():
        insert(direct, "self.direct.projection = (self.ports.len(), count);", gap)
    insert(script / "rows/graph/width.rs", ".extend(items.keys().cloned());",
           step("columns", "items.len()"))
    insert(graph, "let original = self.family_shapes().then(|| self.snapshot());",
           "if original.is_some() {" + step("family") + "}")

    # Count the exact search predicates and replayed instructions separately.
    select = script / "rows/output_inputs.rs"
    insert(select, "let demands = self.arithmetic;",
           "if inputs.len() > 1 && !demands.is_empty() {" + step("selection", "inputs.len()") + "}")
    insert(select, "demands.iter().any(|d| {", step("candidates"))
    insert(select, "let mut groups = FxHashMap::<Id, Operands>::default();",
           step("index", "demands.len()"))
    insert(select, "let Some(groups) = index.get(carrier) else {", step("probe"), True)
    insert(script / "rows/stored.rs",
           "pub(super) fn value(&mut self, g: &mut Graph, id: Id) -> Id {", step("intern"))
    unit = script / "rows/opening_program.rs"
    compile_plan = step("compile", "builder.program.code.len()")
    reuse = step("execute", "self.code.len()")
    dispatch = step("inspect")
    field = step("fields", "fields.len()")
    hit = step("lookup")
    other = step("hole")
    if unit.is_file():
        insert(unit, "builder.stage(dom, row, cod, true);", compile_plan)
        insert(unit, "let mut stack = SmallVec::<[Id; 8]>::new();", reuse)
        insert(unit, "fn emit(&mut self, node: &Arc<Ty>, pos: bool) {", dispatch)
        insert(unit, "self.program.code.push(Step::BeginProduct);", field)
        s = unit.read_text()
        for label, action, counter in [
                ("Self::Use(index)", "slots[index]", hit),
                ("Step::Hole(ty, pos)", "instance.open(g, ty, *pos)", other)]:
            anchor = label + " => " + action
            assert s.count(anchor) == 1
            s = s.replace(anchor, label + " => {" + counter + action + "}")
        unit.write_text(s)


runpy.run_path("notes/verification/2026-12-31-main-inference/work.py")["prepare"](tree, measure)
