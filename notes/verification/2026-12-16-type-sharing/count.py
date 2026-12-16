"""Count logical events in a disposable worktree. Run from the repository root."""
from contextlib import ExitStack
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "2026-12-16-row-projection"))
sys.path.insert(0, str(HERE.parent / "2026-12-15-check-types-census/obs/yumark"))
from compare import program as inline
from measure import program as nominal

SCRIPT = Path("crates/yu-core/src/effect/nominal/syntax/script")
SITES = [
    ("ports", "rows/graph", "pub fn port(&mut self) -> Id {"),
    ("rows", "rows/graph", "pub fn row(&mut self) -> Id {"),
    ("generalize", "rows/graph/project", "pub fn generalize(&self, root: Id) -> Option<Scheme> {"),
    ("scan", "rows/graph/project", "left: &mut usize, depth: usize) -> Option<()> {"),
    ("project", "rows/graph/project", "fn read(&self, g: &Graph, i: Id, pos: bool) -> Ty {"),
    ("open", "rows", "fn open(&mut self, g: &mut Graph, ty: &Ty, pos: bool) -> Id {"),
    ("pack_heads", "rows/graph/packed", "heads.push(head.clone());"),
    ("open_heads", "rows/graph/packed", "for head in self.0.iter().rev() {"),
    ("print_heads", "rows/graph/packed", "for head in self.0.iter() {"),
    ("goals", "attached/evidence", "let goal = (Receiver::of(env, input), role, key);"),
    ("answers", "attached/evidence", "fn finish(&self, env: &impl Inputs<T>) -> Result<Answer<T>, Selection> {"),
    ("graph_lookup", "rows/graph/prerequisites", "fn lookup(&self, input: Id, role: u64, key: InputKey) -> Result<Found<'_, Id>, Selection> {"),
    ("closed_lookup", "attached/closed", ") -> Result<Found<'_, &'a Data>, Selection> {"),
    ("select", "attached/application", "let (entry, rule, role, base) = self.attached.select(owner, label, &key, site)?;"),
]
CLONES = [("port_copies", "rows/graph", "Port"), ("head_copies", "rows", "Head")]


def instrument(stack):
    files = {}
    def source(name):
        path = SCRIPT / (name + ".rs") if name else SCRIPT.with_suffix(".rs")
        if path not in files:
            files[path] = path.read_text()
            stack.callback(path.write_text, files[path])
        return path

    names = []
    def mark(label):
        names.append(label)
        return f"\ncrate::effect::nominal::syntax::script::count_event({len(names)-1});\n"

    for name, module, anchor in SITES:
        path = source(module)
        if name == "goals" and anchor not in files[path]:
            anchor = "let goal = (env.identity(input), role, key);"
        assert files[path].count(anchor) == 1, name
        files[path] = files[path].replace(anchor, anchor + mark(name))
    for name, module, ty in CLONES:
        path = source(module)
        match = re.search(r"#\[derive\((.*?)\)\]\nstruct " + ty + r" \{\n([^}]+)\}", files[path])
        fields = re.findall(r"^    (\w+):", match[2], re.MULTILINE)
        files[path] = files[path].replace(match[0], match[0].replace("Clone, ", "", 1).replace(", Clone", "", 1))
        files[path] += (f"\nimpl Clone for {ty} {{ fn clone(&self) -> Self {{"
                        + mark(name) + "Self {"
                        + "".join(f"{f}: self.{f}.clone()," for f in fields) + "} } }\n")
    path = source("")
    files[path] += f"""
const N_EVENTS: usize = {len(names)};
thread_local! {{
    static EVENTS: std::cell::Cell<[usize; N_EVENTS]> = const {{ std::cell::Cell::new([0; N_EVENTS]) }};
}}
fn count_event(i: usize) {{
    EVENTS.with(|cell| {{ let mut a = cell.get(); a[i] += 1; cell.set(a); }});
}}
pub fn take_events() -> [usize; N_EVENTS] {{ EVENTS.with(|cell| cell.take()) }}
"""
    probe = Path("crates/yu-core/examples/type_count.rs")
    assert not probe.exists()
    stack.callback(probe.unlink, missing_ok=True)
    files[probe] = """
use std::io::BufRead;
use yu_core::effect::nominal::syntax::{Prelude, script::take_events};
fn main() {
    for line in std::io::stdin().lock().lines() {
        let src = std::fs::read_to_string(line.unwrap()).unwrap();
        let p = Prelude::standard().unwrap();
        take_events();
        let (image, types) = p.inspect_script(src.into()).unwrap();
        let events = take_events();
        let mut out = vec![];
        let roots = image.run(&mut out, 65536).unwrap();
        println!("{events:?}\\t{types:?} {roots:?} {out:?}");
    }
}
"""
    for path, text in files.items():
        path.write_text(text)
    return names


def run(directory, observations, names):
    cases = {}
    for n in (16, 64, 256, 1024):
        for kind in ("typed", "inline", "mixed"):
            src = nominal("typed", n, True) if kind == "typed" else inline(n, True, kind == "mixed")
            path = directory / f"{kind}{n}.yu"
            path.write_text(src)
            cases[kind, n] = str(path)
    # Initialize shared prelude inference before counting any measured input.
    cmd = ["cargo", "run", "-q", "-p", "yu-core", "--features", "syntax", "--example", "type_count"]
    result = subprocess.run(cmd, input=str(next(iter(cases.values()))) + "\n" + "\n".join(cases.values()) + "\n", text=True,
                            stdout=subprocess.PIPE, check=True, timeout=240)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["input", "size", *names])
    with observations.open("x") as output:
        for (kind, n), line in zip(cases, result.stdout.splitlines()[1:], strict=True):
            events, text = line.split("\t", 1)
            assert "…" not in text
            print(kind, n, text, file=output)
            writer.writerow([kind, n, *map(int, events.strip("[]").split(","))])


if __name__ == "__main__":
    with ExitStack() as stack, tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), Path(sys.argv[1]), instrument(stack))
