"""Build an instrumented copy of the run_entry probe in OUT/tree."""
import os
from pathlib import Path
import re
import subprocess

# These are sums of exclusive durations. In particular, the instruction
# loop also builds constraints, so keep that work separate from both solves.
GROUPS = {
    "FrontEnd": "Front Surface Dependencies Headers",
    "Inference": "Schedule Source Resolve Snapshot Solve Shapes Values Rows Project",
    "Lowering": "Statements Shared Manuscript Dictionary Member Specialize",
    "Preparation": "Ports Layout Centers Complete Exports Cells",
    "Backend": "Shape Emit Closed Link",
    "Finish": "Finish",
}
PHASES = " ".join(GROUPS.values()).split()
SCRIPT = "effect/nominal/syntax/script"
BRANCH = "recursive/branch/compile"


def replace(text, marker, value):
    if text.count(marker) != 1:
        raise ValueError(f"expected one occurrence of {marker!r}")
    return text.replace(marker, value)


def clock(root):
    # Reuse the census clock, aligning the first and last timestamps exactly
    # with those in the uninstrumented driver. Count entries, not resumptions.
    text = (root / "tools/census/inference_time/probe.rs").read_text()
    enum, = re.findall(r"pub enum Phase \{[^}]+\}", text)
    text = replace(text, enum, "pub enum Phase {" + ", ".join(PHASES) + "}")
    assert len(set(PHASES)) == len(PHASES) <= 32 and PHASES[0] == "Front"
    assert text.count("[u64; 7]") == 2
    text = text.replace("[u64; 7]", f"[u64; {len(PHASES)}]")
    text = replace(text, "fn start()", "fn start(start: Instant)")
    text = replace(text, "last: Instant::now()", "last: start")
    text = replace(text, "fn stop()", "fn stop(end: Instant)")
    return replace(text, "clock.last.elapsed()", "end.duration_since(clock.last)")


def runner(text):
    text = replace(text, "let start = Instant::now();", """
        let mut stages = None;
        let start = Instant::now();
        yu_core::census_probe::start(start);""")
    text = replace(text, "let build = start.elapsed().as_nanos();", """
                let end = Instant::now();
                let build = end.duration_since(start).as_nanos();
                stages = Some(yu_core::census_probe::stop(end));""")
    # Format the report after execution and any deferred private checks.
    return replace(text, "let total = start.elapsed().as_nanos();", """
        let total = start.elapsed().as_nanos();
        println!("@{}", serde_json::to_string(&stages.unwrap()).unwrap());""")


def instrument(root):
    src = root / "crates/yu-core/src"
    files = {}

    def insert(name, marker, phase, after=False):
        path = src / (name + ".rs")
        if path not in files:
            files[path] = path.read_text()
        if phase not in PHASES:
            raise ValueError(phase)
        timer = f"\nlet _stage = crate::census_probe::enter(crate::census_probe::Phase::{phase});\n"
        files[path] = replace(files[path], marker, marker + timer if after else timer + marker)

    def function(name, method, phase):
        text = (src / (name + ".rs")).read_text()
        signature, = re.findall(r"\bfn " + method + r"\b[^{]*\{", text)
        insert(name, signature, phase, after=True)

    function(SCRIPT, "link_script", "Dependencies")
    function(SCRIPT, "compile_body", "Headers")
    # The prelude also contains a generated module loader called surface.
    insert("effect/nominal/syntax/prelude",
           "pub(super) fn surface(&self, text: Arc<str>) -> Result<super::surface::Surface, Diagnostic> {",
           "Surface", after=True)

    for phase, marker in [
        ("Statements", "for (i, item) in statements.iter().enumerate() {"),
        ("Ports", "d.effects.closed()?;"),
        ("Layout", "d.resolve_layouts()?;"),
        ("Centers", "d.resolve_centers(&root)?;"),
        ("Complete", "let checked = d"),
        ("Exports", "let public: exports::Public = public"),
        ("Cells", "let links = crate::recursive::branch::Links {"),
        ("Finish", "if !code.check_steps(&mut d.steps"),
    ]:
        insert(SCRIPT, marker, phase)

    for phase, module, methods in [
        ("Schedule", "rows", "solve_with"),
        ("Source", "rows/source", "check_function_field check_root check_expression solve_component"),
        ("Source", "rows/source/methods", "check_method_body method_graph"),
        ("Source", "rows/source/equality", "equality_premises"),
        ("Source", "rows/stored/terminal", "check"),
        ("Source", "rows/stored", "finish"),
        ("Resolve", "rows/source/handler", "resolve"),
        ("Snapshot", "rows/graph/sites", "snapshot"),
        ("Solve", "rows/defaults", "solve"),
        ("Shapes", "rows/graph", "prepare_shapes"),
        ("Values", "rows/graph", "finish_values"),
        ("Rows", "rows/graph", "route_rows"),
        ("Project", "rows/graph/project", "generalize_slice collapse_cycles"),
        ("Shared", "effects/shared/group", "define_group"),
        ("Manuscript", "render", "render_document"),
        ("Manuscript", "manuscript", "draw_manuscript check_manuscript"),
        ("Dictionary", "attached/application", "call_dictionary call_unary"),
        ("Member", "attached/application", "run_member"),
        ("Specialize", "apply", "finish"),
    ]:
        for method in methods.split():
            function(SCRIPT + "/" + module, method, phase)

    function(BRANCH, "compile", "Shape")
    insert(BRANCH, "let mut layouts = std::collections::BTreeMap::new();", "Emit")
    insert(BRANCH, "let mut signatures = graph.solve(", "Closed")
    insert(BRANCH, "let executable = specialize::link(", "Link")
    insert(BRANCH, "signatures.truncate(public);", "Finish")
    lib = src / "lib.rs"
    files[lib] = replace(lib.read_text(), "pub mod effect;", "pub mod effect;\npub mod census_probe;")
    files[src / "census_probe.rs"] = clock(root)
    return files


def build(out):
    root = out / "tree"
    if not (root / ".git").is_file() or (root / "crates/yu-core/src/census_probe.rs").exists():
        raise ValueError("expected a disposable worktree at OUT/tree")
    files = instrument(root)
    probe = out / "probe.rs"
    files[probe] = runner(probe.read_text())
    original = {path: path.read_bytes() if path.exists() else None for path in files}
    try:
        for path, source in files.items():
            path.write_text(source)
        subprocess.run(["bash", out / "link.sh", "timed"], cwd=root, check=True)
    finally:
        for path, data in original.items():
            if data is None:
                path.unlink(missing_ok=True)
            else:
                path.write_bytes(data)


if __name__ == "__main__":
    build(Path(os.environ["OUT"]).resolve())
