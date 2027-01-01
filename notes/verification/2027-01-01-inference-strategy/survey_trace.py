"""Install ordered event counters in a disposable native e5ad35f2df archive."""

import argparse
from pathlib import Path


def instrument(tree):
    """Compute all changes first, so a missing or ambiguous anchor stops the edit."""
    core = Path("crates/yu-core")
    script = core / "src/effect/nominal/syntax/script"
    rows = script / "rows.rs"
    source = script / "rows/source.rs"
    handler = script / "rows/source/handler.rs"
    graph = script / "rows/graph.rs"
    probe = core / "examples/observe_solver.rs"
    if (tree / probe).exists():
        raise ValueError(f"expected a fresh archive, {probe} already exists")
    changes = {}

    def insert(path, anchor, body, *, before=False):
        if path not in changes:
            changes[path] = (tree / path).read_text(encoding="utf-8")
        text = changes[path]
        if text.count(anchor) != 1:
            raise ValueError(f"{path}: expected one occurrence of {anchor!r}")
        replacement = body + "\n" + anchor if before else anchor + "\n" + body
        changes[path] = text.replace(anchor, replacement)

    insert(rows, "        let mut instance = Instance {\n            arithmetic: &self.arithmetic,",
           '        eprintln!("I");', before=True)
    insert(rows, "let suspend = revision.is_none() && schedule.preview.is_none() && self.suspendable();",
           '''        eprintln!("G {} {} {} {} {}", group.len(), schedule.preview.is_some() as u8,
            revision.is_some() as u8, linked_waits.is_some() as u8, schedule.imported.is_some() as u8);
        let _group = Observation;''')
    insert(rows, "schedule.defer(*owner, Rc::as_ptr(&group[target]));",
           '                    eprintln!("H {} {}", site(&group[*owner]), site(&group[target]));')
    insert(rows, "fn defer(&mut self, owner: usize, target: *const Definition) {",
           '        eprintln!("F");')
    changes[rows] += """
struct Observation;
impl Drop for Observation {
    fn drop(&mut self) { eprintln!("E"); }
}

fn site(f: &Definition) -> usize {
    thread_local! {
        static NODES: std::cell::RefCell<HashMap<Node, usize>> = Default::default();
    }
    NODES.with(|m| {
        let mut m = m.borrow_mut();
        let i = m.len();
        *m.entry(f.body.clone()).or_insert(i)
    })
}
"""
    insert(source, ") -> Option<Check<Component>> {",
           '''    eprintln!("C {} {} {} {} {} {} {}", site(fs[0]), fs.len(), lexical.is_some() as u8,
        schedule.preview.is_some() as u8, schedule.shape_only as u8, schedule.members_only as u8, fs[0].recursive.get() as u8);
    let _component = Observation;''')
    # U belongs to this component, including LocalLayouts. Early returns have no U.
    insert(source, "    Some(Ok(\n        schemes.map_or(Component::LocalLayouts, Component::Exported)",
           '    eprintln!("U {}", schemes.is_some() as u8);', before=True)
    insert(handler, "g.plan_constructions(d, None);",
           '''    eprintln!("B {} {} {} {}", g.next_port(), dots.len(), schedule.shape_only as u8, schedule.members_only as u8);
    let _body = Observation;''')
    insert(handler, "let mut solved = g.decision_probe();",
           '        eprintln!("D {} {}", g.next_port(), dots.len());')
    insert(script / "rows/defaults.rs", "pub fn solve(&mut self) -> Option<bool> {",
           '        eprintln!("S {}", self.next_port());')
    insert(graph, "fn check_bounds(&mut self) -> Option<bool> {",
           '        eprintln!("K {} {}", self.ports.len(), self.decision_only as u8);')
    insert(graph, "pub fn port(&mut self) -> Id {", '        eprintln!("P");')
    insert(script / "rows/graph/sites.rs", "fn snapshot(&mut self) -> Self {",
           '        eprintln!("N {}", self.next_port());')
    changes[probe] = """
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        eprintln!("A {}", path.file_stem().unwrap().to_str().unwrap());
        let checked = lib.check_at(text.into(), Some(&path), false).unwrap();
        println!("{:?} {checked:?}", path.display());
        eprintln!("E");
    }
}
"""
    return changes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    archive = parser.parse_args().archive.resolve(strict=True)
    if any((p / ".git").exists() for p in (archive, *archive.parents)):
        parser.error("use a disposable git archive outside all worktrees")
    for path, text in instrument(archive).items():
        (archive / path).write_text(text, encoding="utf-8")
