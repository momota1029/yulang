"""Count visits and distinct syntax nodes within each check in an archive."""
from pathlib import Path
import runpy
import sys

tree = Path(sys.argv[1])
lib = tree / "crates/yu-core/src/lib.rs"


# The shared preparer locates the empty wave by the exact condition
# in the control. Restore the revision's expression before adding visits.
wave = tree / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph/lists/elements.rs"
old = "!products && !self.ports.iter().any(|p| p.lower != Bound::NEVER)"
new = "!products && !self.positive_ports().any(|(_, p)| p.lower != Bound::NEVER)"
changed = new in wave.read_text()
if changed:
    wave.write_text(wave.read_text().replace(new, old))


def stages(script, insert, step):
    if changed:
        assert wave.read_text().count(old) == 1
        wave.write_text(wave.read_text().replace(old, new))
    with lib.open("a") as f:
        f.write("""
thread_local! {
    static VISITED: std::cell::RefCell<std::collections::HashSet<(usize,yu_syntax::SyntaxNode)>> =
        Default::default();
}
pub(crate) fn occurrence(phase: usize, n: &yu_syntax::SyntaxNode) -> usize {
    VISITED.with_borrow_mut(|set|set.insert((phase,n.clone()))) as usize
}
""")
    events = [
        ("chain", "rows/source.rs", "fn chain(&mut self, n: &Node, now: Id) -> Option<Id> {", "n"),
        ("driver", "expression.rs", "fn emit_expression(&mut self, env: &mut Env, n: &Node) -> Check<Data> {", "n"),
        ("body", "apply.rs", "self.function_numbers(f, &mut local);", "&f.body"),
    ]
    for i, (label, file, site, node) in enumerate(events):
        insert(script / file, site, step(label, f"crate::occurrence({i},{node})"))
    insert(script.with_suffix(".rs"), "fn single(n: &Node) -> Check<Node> {",
           "if matches!(n.kind(), K::MlArgument | K::ColonApplicationTail) {" + step("unary") + "}")
    insert(script / "apply.rs", "pub fn read(tail: &Node) -> Check<Self> {", step("callsites"))

    source = script / "rows/source.rs"
    insert(source, "for &f in fs {\n        let mut params = LexicalPorts::new();",
           step("component", "crate::occurrence(10, &f.body)") +
           "\nif lexical.is_some() {" + step("lexical", "crate::occurrence(11, &f.body)") + "}")
    insert(source, "source.defaults(defaults)?;", step("entered", "crate::occurrence(12, &f.body)"))
    insert(source, "let valid = handler::solve_body(d, &locals, g, dots, schedule)?;",
           step("built", "fs.len()"), True)
    insert(script / "rows.rs",
           "let mut instance = Instance {\n            arithmetic: &self.arithmetic,",
           step("opened", "site.map_or(0, |n| crate::occurrence(13, n))"), True)
    insert(script / "rows.rs", "fn open(&mut self, g: &mut Graph, ty: &Ty, pos: bool) -> Id {",
           step("instance"))
    insert(script / "rows/graph.rs", "pub fn port(&mut self) -> Id {", step("ports"))
    insert(script / "apply.rs", "self.function_numbers(f, &mut local);",
           "if f.receiver.is_some() { " + step("method", "crate::occurrence(14, &f.body)") +
           " } else if !f.module_binding { " + step("local", "crate::occurrence(15, &f.body)") +
           " } else { " + step("module", "crate::occurrence(16, &f.body)") + " }", True)
    insert(script / "rows.rs", "suspended.record(component, group, schedule, self.missed_slot.get());",
           "match schedule.blocker { retry::Missing::None => {" + step("sleep") +
           "}, retry::Missing::Blocked(_) => {" + step("blocked") +
           "}, retry::Missing::Retry => {" + step("retry") + "} }")
    insert(script / "text.rs", "fn primitive_call(&mut self, op: Primitive, args: [usize; 3]) -> Data {",
           step("primitive", "op.source_arity()"))
    graph = script / "rows/graph.rs"
    defaults = script / "rows/defaults.rs"
    cuts = script / "rows/graph/default_shapes.rs"
    envelope = script / "rows/graph/envelope.rs"
    upper = script / "rows/graph/upper.rs"
    def rec(path, anchor, event, expr="self.work_ports()"):
        insert(path, anchor, step(event, expr))
    rec(defaults, 'pub(super) fn solve_from(&mut self, parent: Option<&mut Graph>) -> Option<bool> {', 'from')
    rec(defaults, 'let mut pending = std::mem::take(&mut self.pending_calls);', 'suspended')
    rec(defaults, 'while !pending.is_empty() {', 'pending_round')
    rec(defaults, 'let mut aligned = None;', 'cuts')
    rec(graph, 'fn solve_after_writes(&mut self, prefix: Option<&mut ShapeWork>) -> Option<bool> {', 'shaped')
    rec(graph, 'fn finish_values_from(&mut self, mut initial: UpperDelta) -> Option<bool> {', 'values')
    rec(graph, 'if prefix.is_none() && self.only_scalar_edges() {','scalar')
    rec(graph, 'let shapes = model.install(self);', 'enveloped')
    rec(graph, 'self.split_fixed_product_joins();', 'separate')
    rec(graph, 'fn initial_shapes(&self) -> shape::Classes {', 'classes')
    rec(envelope, 'pub(super) fn build(g: &Graph) -> Option<Self> {', 'attempts', 'g.work_ports()')
    rec(envelope, 'let reads = Reads::close(g, &mut shapes)?;', 'read_done', 'g.work_ports()')
    rec(envelope, 'let mut shapes = g.initial_shapes();', 'constructed','g.work_ports()')
    rec(envelope, 'tests::observe();', 'closed','g.work_ports()')
    rec(upper, 'while let Some(i) = work.pop() {','transmissions','self.before[i].len()')
    rec(upper, 'if merged != old {','changed_upper','(old.is_some()) as usize')
    rec(cuts, 'fn check_operator_cut(&mut self) -> bool {','op_cut')
    rec(cuts, 'fn resume_defaults(&mut self, cut: Cut, mut aligned: Self) -> bool {','resume')
    rec(script / 'rows/source/handler.rs', 'g.release_methods();', 'finish','g.work_ports()')
    rec(script / 'rows/graph/sites.rs','fn decision_probe(&mut self) -> Self {', 'probe')
    insert(graph, 'fn check_bounds(&mut self) -> Option<bool> {',
           'if self.decision_only { '+step("decision_bounds","self.work_ports()")+' }')
    # Actual iterator visits. Preserve short-circuiting on failure.
    def visits(path, anchor, suffix, label):
        text = path.read_text()
        key = anchor + suffix
        assert text.count(key) == 1, key
        tick = ".inspect(|_| {" + step(label) + "})"
        path.write_text(text.replace(key, anchor + tick + suffix))

    both = "opposed_ports" in graph.read_text()
    start = 'let failure = self.'
    insert(graph, start, step("available_caps", "self.capped_ports().count()"), True)
    visits(graph, start + ('opposed_ports()' if both else 'capped_ports()'), '.find_map', 'bounds_read')
    visits(envelope, 'self.positive_ports()' if both else 'self.ports\n            .iter()\n            .enumerate()',
           '\n            .all(|(i, p)| p.lower', 'evidence_read')
    elements = script / "rows/graph/lists/elements.rs"
    visits(elements, '!products && !self.' + ('positive_ports()' if both else 'ports.iter()'),
           '.any(', 'wave_read')
    columns = script / "rows/graph/columns.rs"
    origins = columns.parent / "columns/origins.rs"
    path = origins if origins.is_file() else columns
    insert(path, "let mut inputs = Inputs {", step("origins"), True)
    insert(path, "for (name, &id) in bindings.iter() {", step("bindings"))


runpy.run_path("notes/verification/2026-12-31-main-inference/work.py")["prepare"](tree, stages)
key = "fn take_inference_work() -> Work {"
s = lib.read_text()
assert s.count(key) == 1
lib.write_text(s.replace(key, key + " VISITED.with_borrow_mut(|set|set.clear());"))
