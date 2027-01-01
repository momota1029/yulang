"""Count saved value rows for each trial in a disposable source tree."""
from pathlib import Path
import sys

tree = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (tree, *tree.parents))
root = tree / "crates/yu-core"
graph = root / "src/effect/nominal/syntax/script/rows/graph"
main = root / "examples/inference_work.rs"
lib = root / "src/lib.rs"


def edit(path, needle, extra):
    code = path.read_text()
    assert code.count(needle) == 1, (path, needle)
    path.write_text(code.replace(needle, needle + extra))


with lib.open("a") as f:
    f.write("""
thread_local! {
    static BRANCH: std::cell::Cell<[usize; 12]> = const { std::cell::Cell::new([0; 12]) };
}
pub(crate) fn branch_count(field: usize, n: usize) {
    BRANCH.update(|mut row| { row[field] += n; row });
}
pub fn take_branch() -> [usize; 12] { BRANCH.replace([0; 12]) }
""")

edit(main, "let mut cut = None;", " yu_core::take_branch();")
edit(main, "let name = path.file_stem().unwrap().to_str().unwrap();", """
        eprint!("{name}");
        for n in yu_core::take_branch() { eprint!(",{n}"); }
        eprintln!();""")
src = graph / "default_shapes.rs"
edit(graph / "sites.rs", "fn snapshot(&mut self) -> Self {",
     "crate::branch_count(0, 1); crate::branch_count(1, self.ports.len());")
edit(graph / "sites.rs", "fn decision_probe(&mut self) -> Self {",
     "crate::branch_count(2, 1); crate::branch_count(3, self.ports.len());")
edit(src, "fn check_operator_cut(&mut self) -> bool {",
     "crate::branch_count(6, 1); crate::branch_count(7, self.ports.len());")
edit(src, "return self.check_operator_cut();\n        }",
     "crate::branch_count(4, 1); crate::branch_count(5, self.ports.len());")
edit(src, "fn install(self, g: &mut Graph) -> UpperDelta {",
     "crate::branch_count(8, 1); crate::branch_count(9, g.ports.len());")
if "let mut caps: Vec<_>" in src.read_text():
    edit(src, "let mut caps: Vec<_> = self.ports.iter().map(|p| p.upper).collect();",
         "crate::branch_count(10, self.ports.len());")
    edit(src, "fn check_operator_cut(&mut self) -> bool {", "crate::branch_count(11, self.ports.len());")
else:
    branch = graph / "branch.rs"
    edit(branch, "impl Branch {", """
    pub(super) fn records(&self) -> usize {
        self.caps.0.len() + self.outputs.len()
    }
""")
    edit(src, "let mut delta = self.path_bounds_with::<true>(&mut trial);",
         "crate::branch_count(10, trial.records());")
    t = src.read_text()
    point = "trial.discard(self);\n        #[cfg(test)]\n        assert_eq!(original, self.trial_values());"
    assert t.count(point) == 1
    src.write_text(t.replace(point, "crate::branch_count(11, trial.records()); " + point))

ports = graph / "ports.rs"
if "struct Vertices {" in ports.read_text():
    source = ports.read_text()
    marker = ".or_insert_with(|| self.base.as_ref().unwrap()[i])"
    assert source.count(marker) == 1
    ports.write_text(source.replace(marker, """.or_insert_with(|| {
        crate::branch_count(13, 1);
        self.base.as_ref().unwrap()[i]
    })"""))
    edit(ports, "impl Vertices {", """
        pub(super) fn private_len(&self) -> usize {
            self.tail.len() + self.changes.len()
        }
    """)
    edit(graph / "sites.rs", "self.ports.enable_reuse();",
         "crate::branch_count(12, self.ports.private_len());")
    source = lib.read_text()
    lib.write_text(source.replace("[usize; 12]", "[usize; 14]").replace("[0; 12]", "[0; 14]"))
