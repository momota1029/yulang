"""Record snapshot origins and supplied-method outcomes in a disposable archive."""
from pathlib import Path
import sys
tree = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (tree, *tree.parents))
root = tree / "crates/yu-core"
rows = root / "src/effect/nominal/syntax/script/rows"

def edit(path, needle, new):
    code = path.read_text()
    assert code.count(needle) == 1, (path, needle)
    path.write_text(code.replace(needle, new))

main = root / "examples/inference_work.rs"
edit(main, "let mut cut = None;", '''let mut cut = None;
        eprintln!("CASE {}", path.file_stem().unwrap().to_str().unwrap());''')
edit(main, "let work = take_inference_work();", '''eprintln!("REST");
            let work = take_inference_work();''')
for path, name in [(rows/"graph.rs", "pub fn probe("), (rows/"graph/sites.rs","pub(in super::super) fn decision_probe("), (rows/"graph/sites.rs","pub(in super::super) fn snapshot(")]:
    edit(path, name, "#[track_caller]\n    "+name)
for name, label in [("snapshot","S"), ("decision_probe","P")]:
    key = "fn "+name+"(&mut self) -> Self {"
    edit(rows/"graph/sites.rs",key,key+'''
        let loc = std::panic::Location::caller();
        eprintln!("'''+label+''' {} {} {}", loc.file(),loc.line(),self.work_ports());''')

# Only the unmodified collector. Separate successful supplied-method
# plans from the number of attempts counted via snapshot's caller.
p = rows / "source/handler/supplied.rs"
code = p.read_text()
assert code.count("*g = proposed;") == 2
needle = "let mut proposed = g.snapshot();"
code = code.replace(needle, 'eprintln!("A {}",g.work_ports());\n        ' + needle, 1)
p.write_text(code.replace("*g = proposed;", 'eprintln!("Y {}",g.work_ports()); *g = proposed;', 1))
