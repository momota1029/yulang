"""Show arithmetic nodes for each traversal of 4,096 or more elements."""
from pathlib import Path

p = Path("crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes.rs")
s = p.read_text()
for decl in ("enum Expr",):
    assert s.count(decl + " {") == 1
    s = s.replace(decl + " {", "#[derive(Debug)]\n" + decl + " {")
needle = "        if let Some(final_state) = self.columns.fold"
assert s.count(needle) == 1
p.write_text(s.replace(needle, """        if grid.width >= 4096 {
            let nodes: Vec<_> = code.nodes.iter().map(|n| n.op).collect();
            eprintln!("LANES {} {} fold={} mask={:?} {:?} {:?}",
                      grid.width, output.len(), code.fold, code.mask(), nodes, code.outputs);
        }
""" + needle))
