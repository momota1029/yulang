"""Add retry and receiver-wave events to a disposable archive, after instrument.py."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
src = root / "crates/yu-core/src"
rows = src / "effect/nominal/syntax/script/rows"


def change(path, old, new):
    p = rows / (path + ".rs") if isinstance(path, str) else path
    s = p.read_text()
    assert s.count(old) == 1, (path, old, s.count(old))
    p.write_text(s.replace(old, new))


def top(p, name, block, caller=False):
    if isinstance(p, str):
        p = rows / (p + ".rs")
    s = p.read_text()
    k = "fn " + name
    assert s.count(k) == 1, (p, k, s.count(k))
    at = s.index("{", s.index(k)) + 1
    s = s[:at] + "\n" + block + "\n" + s[at:]
    if caller:
        start = s.rindex("\n", 0, s.index(k))
        s = s[:start] + "\n    #[track_caller]" + s[start:]
    p.write_text(s)


with (src / 'lib.rs').open('a') as f:
    f.write("""
struct RetryTrace;
impl Drop for RetryTrace {
    fn drop(&mut self) { eprintln!("POP"); }
}
""")

for path, name in [
    (rows.with_suffix('.rs'), "solve_with("),
    ("source", "check_expression_once("),
    ("source", "check_root("),
    ("source", "check_function_field("),
    ("source/local", "probe_owners("),
    ("source/local", "local_functions("),
    ("source/result_calls", "preview_uses<"),
    ("stored", "solve("),
    ("source/handler", "solve_in("),
]:
    top(path, name, """
    let at = std::panic::Location::caller();
    eprintln!("PUSH LABEL {} {}", at.file(), at.line());
    let _scope = crate::RetryTrace;""".replace("LABEL", name[:-1]), True)

top(rows.with_suffix('.rs'), "defer(", """
    eprintln!("WAIT {} {}", owner, self.ids.contains_key(&target) as u8);""")
change(rows.with_suffix('.rs'), '            let saved = initial.take();',
       '            eprintln!("PARTITION");\n            let saved = initial.take();')
change("source", '    eprintln!("END {}", match &observed {', """
    eprintln!("STATUS {} {} {} {} {} {} {}",
        match schedule.blocker {
            retry::Missing::None => "clear", retry::Missing::Blocked(_) => "blocked",
            retry::Missing::Outside { .. } => "outside", retry::Missing::Retry => "retry",
        }, d.missed_slot.get() as u8, schedule.requested as u8, schedule.waiting as u8,
        schedule.invalid.is_some() as u8, schedule.missing.is_some() as u8, schedule.changed as u8);
    eprintln!("END {}", match &observed {""")
change("source/handler", '        let mut solved = g.decision_probe();', """
        eprintln!("WAVE {} {} {} {} {} {} {}", dots.len(), positions.len(), reads.len(),
            g.pending_infix.len(), dots.iter().filter(|dot| dot.index.is_some()).count(),
            dots.iter().filter(|dot| matches!(dot.key, Field::Index(_))).count(),
            g.field_uses.len());
        let mut solved = g.decision_probe();""")
if "solved.infix_model()" in (rows / "source/handler.rs").read_text():
    change("source/handler", "            solved.solve_inner(Some(plan))",
           '            eprintln!("RETAIN");\n            solved.solve_inner(Some(plan))')
    top("graph/envelope", "finish_infix(", 'eprintln!("EXTEND");')
    change("graph/envelope", "                    let result = self.solve_inner(",
           '                    eprintln!("REUSE");\n                    let result = self.solve_inner(')
    change("source/handler", "        match answer {",
           '        eprintln!("ANSWER {:?}", answer);\n        match answer {')
else:
    change("source/handler", "        match cut.solve(&mut solved, g) {", """
        let answer = cut.solve(&mut solved, g);
        eprintln!("ANSWER {:?}", answer);
        match answer {""")
change("graph", "    pub(super) fn visit_graph(&self, tag: &str) {", """
    pub(super) fn visit_graph(&self, tag: &str) {
        if tag == "solve_from" {
            let edges = self.pending.iter().map(|(a,b)|format!("{a}:{b}"))
                .collect::<Vec<_>>().join(",");
            eprintln!("EDGES {} {} {} {} {} {} {} {} {} {} {} {} {} {} /{}",
                self.defaults.len(), self.pending_calls.len(), self.pending_reads.len(),
                self.indexed_writes.len(), self.casts.is_some() as u8,
                self.families.is_some() as u8, self.has_top as u8, self.has_nominal_heads() as u8,
                self.elements.len(), self.products.len(), self.positions.len(),
                self.has_structured_bounds() as u8, self.has_dense_operations() as u8,
                self.spreads.len(), edges);
        }""")
top("graph/envelope/support", "solve(", 'eprintln!("CUT {}", self.saved.get().is_some_and(|x|x.is_some()) as u8);')
top("graph/envelope", "build(", 'g.visit_graph("envelope");')
top("graph", "align_products(", 'self.visit_graph("align");')
