"""Build a disposable inspect_at with exclusive timers for each phase."""
from functools import partial
from pathlib import Path
import re
import sys

import build

PHASES = """Front Parse Project Names Imports Headers Tables Scope Statements
    Check Schedule Inference Solve Shared Draw Apply Member Specialize
    Ports Layout Centers Complete Exports Cells Shape Emit Closed Link Finish""".split()


DETAIL = {
    "apply": "finish supply_in c_call single_argument",
    "product": "bind_pattern record construct expect",
    "expression": "emit_expression project apply",
    "bindings": "statement declaration",
    "flow": "for_in",
    "effects/tail": "recursive_body",
    "effects/methods": "receivers",
    "attached/variants": "construct_shape",
    "text": "primitive_builtin",
    "": "lookup_value global_entry",
}
METHODS = ["Front"] + [name for names in DETAIL.values() for name in names.split()]


def instrument(src, original, *, bodies=False, detail=False, visits=False):
    phases = ["Front", *(f"Stage{i}" for i in range(1, len(METHODS)))] if detail else PHASES
    def write(path, text):
        if path not in original:
            original[path] = path.read_bytes() if path.exists() else None
        path.write_text(text)

    def replace(name, marker, replacement):
        path = src / (name + ".rs")
        text = path.read_text()
        if text.count(marker) != 1:
            raise ValueError((path, marker, text.count(marker)))
        write(path, text.replace(marker, replacement))

    def timer(phase):
        assert phase in phases
        return f"let _stage=crate::census_probe::enter(crate::census_probe::Phase::{phase});\n"

    def before(name, marker, phase):
        replace(name, marker, timer(phase) + marker)

    def function(name, method, phase):
        text = (src / (name + ".rs")).read_text()
        [signature] = re.findall(r"\bfn " + method + r"\b[^{]*\{", text)
        replace(name, signature, signature + "\n" + timer(phase))

    probe = (build.HERE / "probe.rs").read_text()
    probe = re.sub(r"pub enum Phase \{[^}]*}", "pub enum Phase {" + ",".join(phases) + "}", probe)
    probe = probe.replace("[u64; 7]", f"[u64; {len(phases)}]")
    if bodies:
        probe = probe.replace("pub struct Report {", """pub struct Report {
    pub bodies: std::collections::BTreeMap<u32, (u64, u64)>,""")
        probe = probe.replace("struct Clock {", "struct Clock { body: u32,")
        probe = probe.replace("Some(Clock {", "Some(Clock { body: 0,")
        probe = probe.replace("clock.last = now;", """
        if matches!(clock.phase, Phase::Specialize) {
            clock.report.bodies.entry(clock.body).or_default().1 += now.duration_since(clock.last).as_nanos() as u64;
        }
        clock.last = now;""")
        probe += """
pub struct Body(u32);
impl Drop for Body {
    fn drop(&mut self) {
        CLOCK.with_borrow_mut(|c| if let Some(c) = c { c.body = self.0; });
    }
}
pub fn body(offset: u32) -> Body {
    CLOCK.with_borrow_mut(|slot| {
        let Some(c) = slot else { return Body(0); };
        c.report.bodies.entry(offset).or_default().0 += 1;
        Body(std::mem::replace(&mut c.body, offset))
    })
}
"""
    if visits:
        probe = Path(__file__).with_name("visits.rs").read_text()
    write(src / "census_probe.rs", probe)
    write(src.parent / "examples/census_time.rs", (build.HERE / "runner.rs").read_text())
    replace("lib", "pub mod effect;", "pub mod effect;\npub mod census_probe;")

    script = build.SCRIPT
    if visits:
        for file, marker, code in [
            ("apply", "if let Some(s) = &f.scheme {", """
                crate::census_probe::visit("finish", &f.body, None);
                crate::census_probe::visit("finish_site", &f.body, Some(site));"""),
            ("attached/application", "// Selection errors point at the method.", """
                crate::census_probe::visit("member", &body.expr, None);
                crate::census_probe::visit("member_site", &body.expr, Some(site));"""),
            ("rows/source/methods", "if let Some(calls) = body.checked.get() {",
             'crate::census_probe::visit("check_method", &body.expr, None);'),
            ("rows/source/methods", "let mut g = Graph::with_casts(self);",
             'crate::census_probe::visit("method_graph", &body.expr, None);'),
            ("expression", "// Grouping and ML argument wrappers",
             'crate::census_probe::visit("expression", n, None);'),
            ("expression", "if let condition::SavedGroup::Operand(nodes) = &*chain {",
             'crate::census_probe::visit("chain_hit", n, None);'),
            ("expression", "let mut receivers = self.receivers(env, nodes)?;", """
                crate::census_probe::visit("apply", first, None);
                if rest.is_empty() && matches!(first.kind(), K::IdentifierExpression
                    | K::IntegerLiteral | K::FloatLiteral | K::StringLiteral) {
                    crate::census_probe::visit("single", first, None);
                }"""),
            ("product", "// §4.2. A hole can also be one component",
             'crate::census_probe::visit("expect", ty, None);'),
        ]:
            replace(script + "/" + file, marker, code + "\n" + marker)
        return
    if detail:
        for name, methods in DETAIL.items():
            for method in methods.split():
                function(script + ("/" + name if name else ""), method, phases[METHODS.index(method)])
        return
    syntax = script.removesuffix("script")
    function(syntax + "prelude", "surface", "Parse")
    before(syntax + "prelude", "super::binders::exports(&surface.root)?;", "Names")
    function(syntax + "surface", "project_root", "Project")
    for phase, marker in [
        ("Names", "let (revision, document, items) = match reuse"),
        ("Imports", "let mut d = self.script_driver(imports)?;"),
        ("Headers", "let mut roles = Vec::new();"),
        ("Names", "let file_scope;"),
        ("Headers", "if d.effects.catalog.has_unresolved_replies()"),
        ("Tables", "for role in roles {"),
        ("Scope", "let mut aliases = scope.public_aliases"),
        ("Statements", "for (i, item) in statements.iter().enumerate() {"),
        ("Ports", "d.effects.closed()?;"),
        ("Layout", "d.resolve_layouts()?;"),
        ("Centers", "d.resolve_centers(&root)?;"),
        ("Complete", "let checked = d"),
        ("Exports", "let public: exports::Public = public"),
        ("Cells", "let links = crate::recursive::branch::Links {"),
        ("Finish", "if !code.check_steps(&mut d.steps"),
    ]:
        before(script, marker, phase)
    for phase, name, methods in [
        ("Check", "rows/stored/terminal", "check"),
        ("Check", "rows/source/methods", "check_method_body"),
        ("Schedule", "rows", "solve_with"),
        ("Inference", "rows/source", "check_expression solve_component"),
        ("Inference", "rows/source/methods", "method_graph"),
        ("Inference", "rows/source/handler", "resolve"),
        ("Solve", "rows/defaults", "solve"),
        ("Shared", "effects/shared/group", "define_group"),
        ("Draw", "render", "render_document"),
        ("Draw", "manuscript", "draw_manuscript check_manuscript"),
        ("Apply", "attached/application", "call_dictionary call_unary"),
        ("Member", "attached/application", "run_member"),
        ("Specialize", "apply", "finish"),
    ]:
        for method in methods.split():
            function(script + "/" + name, method, phase)
    if bodies:
        # Set the new offset only after the clock charges the caller.
        path = script + "/apply"
        replace(path, timer("Specialize"), """let _body;
let _stage=crate::census_probe::enter(crate::census_probe::Phase::Specialize);
_body=crate::census_probe::body(f.body.text_range().start().into());
""")
    branch = "recursive/branch/compile"
    function(branch, "compile", "Shape")
    before(branch, "let mut layouts = std::collections::BTreeMap::new();", "Emit")
    before(branch, "let mut signatures = graph.solve(", "Closed")
    before(branch, "let executable = specialize::link(", "Link")


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    probe = partial(instrument, bodies="--bodies" in sys.argv, detail="--detail" in sys.argv,
                    visits="--visits" in sys.argv)
    build.build(sys.argv[2], root / "profile-target", root / sys.argv[3], instrument_source=probe)
