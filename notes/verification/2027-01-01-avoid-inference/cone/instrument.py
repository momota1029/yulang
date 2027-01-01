"""Install one paired constructor walk in a disposable archive."""
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("need an archive outside any worktree")
core = root / "crates/yu-core"
shape = core / "src/effect/nominal/syntax/script/rows/shape.rs"
source = shape.read_text()
fields = ("checks reject slots live eligible seeds candidates initial added seedless "
          "skipped_slots old_starts new_starts old_first new_first old_children new_children "
          "old_done new_done old_resume new_resume equal").split()
size = str(len(fields))
example = core / "examples/cone.rs"
if example.exists():
    raise FileExistsError(example)


def change(old, new):
    global source
    if source.count(old) != 1:
        raise ValueError(old)
    source = source.replace(old, new)


change("    parent: Vec<Cell>,", """    parent: Vec<Cell>,
    audit: Vec<Seed>,""")
change("        Self {\n            parent,", """        let mut audit = vec![Seed::default(); shape.len()];
        for (owner, cell) in parent.iter().enumerate() {
            if let Some(i) = cell.slot() {
                let initial = match shape[i] {
                    Shape::Arrow(a, b) => a >= owner || b >= owner,
                    Shape::List(a) => a >= owner,
                    Shape::Variant(_) => variants[&owner].1 >= owner,
                    Shape::Product(_) | Shape::Conflict => true,
                    Shape::Unknown => unreachable!(),
                };
                audit[i] = Seed { owner, initial, merged: false };
            }
        }
        Self {
            audit,
            parent,""")
# Include merges into a live class on *either* side. Mark the surviving slot.
change("        let Some(right) = other.slot() else {", """        if let Some(i) = self.parent[x].slot().or(other.slot()) {
            self.audit[i].merged = true;
        }
        let Some(right) = other.slot() else {""")
change("            self.parent.push(Cell::link(root));", """            self.parent.push(Cell::link(root));
            let i = self.slot(root).unwrap(); self.audit[i].merged = true;""")

change("    pub(super) fn acyclic(&self) -> Option<()> {", """    fn walk(&self, filtered: bool, count: &mut Count) -> Option<()> {""")
change("        for (start, head) in self.shape.iter().enumerate() {", """        for (start, head) in self.shape.iter().enumerate() {
            if filtered && !self.audit[start].marked() { continue; }""")
change("            let mut i = start;", """            count.starts += 1;
            let mut i = start;""")
change("                marks[i] = Mark::Active;", """                if marks[i] == Mark::New { count.first += 1; }
                else { assert!(marks[i] == Mark::Active); count.resume += 1; }
                marks[i] = Mark::Active;""")
change("                let pending = |child: Id| {", """                let mut pending = |child: Id| {
                    count.children += 1;""")
change("                    marks[i] = Mark::Done;", """                    count.done += 1;
                    marks[i] = Mark::Done;""")
# Copy the independent dense oracle already used by the unit tests.
dense = source[source.index("    fn relabel("):source.index("    #[test]\n    fn cycles_and_unresolved")]
probe = Path(__file__).with_name("probe.rs").read_text()
shape.write_text(source + "\n" + probe.replace("// ORACLE", dense).replace("WIDTH", size))

with (core / "src/lib.rs").open("a") as out:
    out.write("""
static CONE: [std::sync::atomic::AtomicUsize; WIDTH] =
    [const { std::sync::atomic::AtomicUsize::new(0) }; WIDTH];
fn cone_record(values: [usize; WIDTH]) {
    for (cell, value) in CONE.iter().zip(values) {
        cell.fetch_add(value, std::sync::atomic::Ordering::Relaxed);
    }
}
pub fn cone_read() -> [usize; WIDTH] {
    std::array::from_fn(|i| CONE[i].swap(0, std::sync::atomic::Ordering::Relaxed))
}
""".replace("WIDTH", size))
example.write_text("""
use std::{env, fs, path::PathBuf};
use yu_core::{cone_read, effect::nominal::syntax::Prelude};
fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case,HEADER");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        cone_read();
        lib.check_at(text.into(), Some(&path), false).unwrap();
        print!("{}", path.file_stem().unwrap().to_str().unwrap());
        for n in cone_read() { print!(",{n}"); }
        println!();
    }
}
""".replace("HEADER", ",".join(fields)))
