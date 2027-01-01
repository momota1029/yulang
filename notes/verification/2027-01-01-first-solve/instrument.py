"""Augment the disposable inference_work archive with physical copy counts."""
from pathlib import Path
import sys

tree = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (tree, *tree.parents))
root = tree / "crates/yu-core"
graph = root / "src/effect/nominal/syntax/script/rows/graph"
main = root / "examples/inference_work.rs"
lib = root / "src/lib.rs"


def replace(path, needle, new):
    code = path.read_text()
    assert code.count(needle) == 1, (path, needle)
    path.write_text(code.replace(needle, new))


with lib.open("a") as f:
    f.write("""
thread_local! {
    static MATERIAL: std::cell::Cell<[usize; 9]> = const { std::cell::Cell::new([0; 9]) };
}
pub(crate) fn work_count(field: usize, n: usize) {
    MATERIAL.update(|mut row| { row[field] += n; row });
}
pub fn take_material() -> [usize; 9] { MATERIAL.replace([0; 9]) }
pub(crate) fn copied<T>(data: &[T]) {
    let name = std::any::type_name::<T>();
    let group = if name.ends_with("::Port") { 0 } else if name == "usize" { 1 }
        else if name.contains("SmallVec") { 2 } else { 3 };
    work_count(group, data.len());
    work_count(4, std::mem::size_of_val(data));
}
""")

ports = graph / "ports.rs"
for call in ["copy.values.extend(self.values.iter().map(copy_edges));",
             "copy.values.extend_from_slice(&self.values);"]:
    replace(ports, call, "crate::copied(&self.values); " + call)
ops = graph / "operators/inputs.rs"
start = "let mut inputs = Self::empty(g);"
replace(ops, start, start + "crate::work_count(5, g.ports.len());")
if "division.resize" in ops.read_text():
    start = "division.resize(g.ports.len(), Id::MAX);"
    replace(ops, start, start + "crate::work_count(7, g.ports.len());")
    start = "let mut inputs = Self::empty(g);"
    replace(ops, start, start + "crate::work_count(6, g.ports.len());")
else:
    start = "self.rows.push(Entry {"
    replace(ops, start, "crate::work_count(6, 1); " + start)
    start = "self.index.resize(i + 1, 0);"
    replace(ops, start, "crate::work_count(8, i + 1 - self.index.len()); " + start)

replace(main, "let mut cut = None;", "let mut cut = None; yu_core::take_material();")
name = "let name = path.file_stem().unwrap().to_str().unwrap();"
replace(main, name, name + """
        eprint!("{name}");
        for n in yu_core::take_material() { eprint!(",{n}"); }
        eprintln!();""")
