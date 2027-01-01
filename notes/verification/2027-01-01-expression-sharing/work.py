"""Count visits and distinct syntax nodes within each check in an archive."""
from pathlib import Path
import runpy
import sys

tree = Path(sys.argv[1])
lib = tree / "crates/yu-core/src/lib.rs"


def stages(script, insert, step):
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
