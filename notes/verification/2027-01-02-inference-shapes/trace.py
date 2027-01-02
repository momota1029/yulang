"""Count operations in the private source archive, on the checking thread."""
from pathlib import Path
import re
import sys

base = Path(sys.argv[1])
src = base / "src/crates/yu-core/src"
path = src / "effect/nominal/syntax/script/rows/shape.rs"
s = path.read_text()


def replace(old, new, count=1):
    global s
    assert s.count(old) == count, old
    s = s.replace(old, new)


def after(old, extra, count=1):
    replace(old, old + "\n" + extra, count)


after("parent: Vec<Cell>,", """
    seen: bool,
    changed: bool,
    won: Vec<bool>,
    deep: bool,""")
after("Self {\n            parent,", """
            seen: false, changed: false, won: Vec::new(), deep: false,""")
for lhs, rhs in [("b", "a"), ("y", "x")]:
    old = ("self.parent[b] = Cell::link(a);" if lhs == "b" else
           "let other = std::mem::replace(&mut self.parent[y], Cell::link(x));")
    after(old, f"""
        self.won.resize(self.parent.len(), false);
        self.deep |= self.won[{lhs}];
        self.won[{rhs}] = true;
        self.changed = true;""")
after("self.parent.push(Cell::link(root));", """
        self.won.resize(self.parent.len(), false);
        self.won[root] = true;
        self.changed = true;""")
after("fn root(&mut self, mut i: Id) -> Id {", "let mut hops = 0; hit!(roots);")
replace("return p;\n            };", "distance(hops + 1); return p;\n            };")
after("self.parent[i] = Cell::link(q);", "hops += 2; hit!(halves);")
replace("        i\n    }\n\n    // Additional", "        distance(hops); i\n    }\n\n    // Additional")
after("fn representative(&self, i: Id) -> Id {", "hit!(representatives);")
after("fn slot(&self, i: Id) -> Option<usize> {", "hit!(slots);")
replace("Some(parent) => self.parent[parent].slot(),",
        "Some(parent) => {hit!(indirect_slots); self.parent[parent].slot()},")
after("fn compress(&mut self) {", """
    let n = self.len();
    hit!(passes); hit!(cells, n);
    if self.seen { hit!(repeated); hit!(repeat_cells, n); }
    if !self.changed { hit!(clean); hit!(clean_cells, n); }
    if !self.deep { hit!(shallow); hit!(shallow_cells, n); }
    let mut wrote = false;""")
replace("if let Some(p) = self.parent[i].parent()\n                &&",
        "if let Some(p) = self.parent[i].parent() { hit!(links); if")
after("self.parent[i] = Cell::link(self.root(p));", """
            assert!(self.deep);
            wrote = true; hit!(rewrites); }""")
after("wrote = true; hit!(rewrites); }\n            }\n        }", """
    if wrote { hit!(dirty); hit!(dirty_cells, n); }
    self.seen = true; self.changed = false; self.deep = false;""")
after("let (x, y) = (self.root(x), self.root(y));", "hit!(equations);", 2)
after("let right = other.slot();", """
    match (left, right) {
        (None, None) => hit!(free_free),
        (None, _) => hit!(free_known),
        (_, None) => hit!(known_free),
        _ => hit!(known_known),
    }
    let before = work.len();""")
replace("        Some(())\n    }\n\n    // DemandCycles.check_iff",
        "        hit!(children, work.len() - before); Some(())\n    }\n\n    // DemandCycles.check_iff")
after("fn acyclic(&self) -> Option<()> {", "hit!(checks); hit!(heads, self.shape.len());")
after("let Some(first) = self.shape.iter().position(Slot::starts_walk) else {", "hit!(no_start);")
after("// for short paths and small skeletons, including in nested probes.", """
    hit!(prefix, first); hit!(marks, self.shape.len());
    if self.shape.len() > 128 {hit!(heap_marks);}""")
after("let mut i = start;", "hit!(starts);")
after("marks[i] = Mark::Active;", """
    match resume {
      Resume::Start => hit!(visited), Resume::Finish => hit!(finish),
      Resume::Output => hit!(output), Resume::Fields => hit!(fields),
    }""")
after("let pending = |child: Id| {", "hit!(probes);")
after("let j = self.slot(child)?;", "hit!(nonfree);")
after("if marks[child] == Mark::Active {", "hit!(cycle);")
after("path.push((i, rest));", "hit!(descents); if path.len() > 4 {hit!(deep_path);}")
s += """
fn distance(hops: usize) {
    hit!(hops, hops);
    match hops {
        0 => hit!(d0), 1 => hit!(d1), 2 => hit!(d2), 3 => hit!(d3), _ => hit!(d4plus),
    }
}
"""
names = sorted(set(re.findall(r'hit!\((\w+)', s)))
s = re.sub(r'hit!\((\w+)(?:, (.*?))?\)(?=;|,)', lambda m:
           f"crate::shape_stats::add({names.index(m[1])}, {m[2] or 1})", s)
assert "hit!" not in s
path.write_text(s)
(src / "shape_stats.rs").write_text("""
use std::cell::Cell;
const N: usize = %d;
thread_local! { static DATA: [Cell<u64>; N] = const { [const { Cell::new(0) }; N] }; }
pub(crate) fn add(k: usize, n: usize) {
    DATA.with(|d| d[k].set(d[k].get() + n as u64));
}
pub fn reset() { DATA.with(|d| d.iter().for_each(|v| v.set(0))); }
pub fn header() { eprintln!("pass,case,file,%s"); }
pub fn dump(pass: usize, name: &str, file: &str) {
    eprint!("{pass},{name},{file}");
    DATA.with(|d| { for v in d { eprint!(",{}", v.get()); } });
    eprintln!();
}
""" % (len(names), ",".join(names)))
with (src / "lib.rs").open("a") as lib:
    lib.write("\npub mod shape_stats;\n")

s = (base / "bench/probe.rs").read_text()
replace("for case in inputs {\n            for (file, text) in case.files {", """
    yu_core::shape_stats::header();
    for pass in 0..2 {
        for case in &inputs {
            for (file, text) in &case.files {
                yu_core::shape_stats::reset();
                let text = text.clone();""")
after('println!("{file:?} {checked:?}");', """
        yu_core::shape_stats::dump(pass, &case.name, file.file_name().unwrap().to_str().unwrap());
    }""")
(base / "probe/probe.rs").write_text(s)
