"""Run on an isolated archive after the call, relocation and label probes."""

import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
script = root / "crates/yu-core/src/effect/nominal/syntax/script"
r = script / "relocate.rs"
src = r.read_text()


def splice(anchor, replacement):
    global src
    assert src.count(anchor) == 1, anchor
    src = src.replace(anchor, replacement)


# Reuse the full R comparison, giving it only the precomputed external map.
compare = src[src.index("fn predict(") : src.index("pub(super) fn finish(")]
compare = compare.replace("fn predict(", "fn compare_scratch(").replace(
    "shift: bool", "map: &HashMap<usize, usize>"
)
compare = (
    compare[: compare.index("            if shift {")]
    + '            return map.get(&i).copied().ok_or("unmapped");\n        }\n'
    + compare[compare.index("        if i >= old.end {") :]
)
assert "shift" not in compare and "external(a," not in compare
splice(
    "struct Mark {",
    """struct Mark {
    shared_start:usize,
    scratch_pool: Vec<Rc<scratch::Shared>>,
    scratch_plan: scratch::Plan,""",
)
splice(
    "        let mark = Mark {",
    """        let mut mark = Mark {
            shared_start:h.executed.len(),
            scratch_pool: scratch::pool(d),
            scratch_plan: scratch::Plan::default(),""",
)
splice(
    "        h.stack.push((key, mark));",
    """        mark.scratch_plan = scratch::plan(h.plans.get(&key), &mark);
        h.stack.push((key, mark));""",
)
splice(
    "        let shift = compare(true);",
    """        let shift = compare(true);
        scratch::report(old, &new);""",
)
# Resolve nesting with the *old* call's actual shared invocations.
# No event from the current body participates in the address prediction.
splice("struct History {", "struct History {\n    executed:Vec<usize>,")
splice(
    "let (key, b) = h.stack.pop().unwrap();",
    """let (key, mut b) = h.stack.pop().unwrap();
        b.scratch_pool.retain(|x| h.executed[b.shared_start..].contains(&x.input));""",
)
src += """
pub(super) fn shared(input:usize) {
    LOG.with_borrow_mut(|h|{
        if !h.stack.is_empty(){h.executed.push(input)}
    });
}
"""
sc = script / "scalar_calls.rs"
text = sc.read_text()
point = "        d.steps.reserve(control.len() + sources.len() + 1);"
assert text.count(point) == 1
sc.write_text(text.replace(point, "        relocate::shared(self.input);\n" + point))
r.write_text(src + "\nmod scratch;\n")
(script / "relocate/scratch.rs").write_text(
    Path(__file__).with_suffix(".rs").read_text() + "\n" + compare
)
with (script / "scalar_calls.rs").open("a") as out:
    out.write("""
impl Cache {
    pub(super) fn scratch_visit(&self, mut visit: impl FnMut(
        &Node, Base, usize, usize, &Option<Rc<rows::arithmetic::Selection>>, &[Step], Data
    )) {
        for ((node, layout, _), entry) in &self.bodies {
            let (Layout::Single(base), Entry::Ready(body)) = (layout, entry) else {continue};
            let Inputs::Single(input_base) = &body.inputs else {continue};
            if base != input_base {continue}
            let Code::Shared(control, output) = &body.code else {continue};
            visit(node, *base, body.input, body.depth, &body.numeric, control,
                  output.tag.data(Expr::Read(output.slot)));
        }
    }
}
""")
