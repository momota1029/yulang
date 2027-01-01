"""Measure work-stack high water and heap growth on the original traversal."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
p = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/graph/exposure.rs"
s = p.read_text()
for prefix, insert in [
    ("let mut dense = (stack.len() > cutoff).then(|| vec![false; slots]);", """
        let start = stack.len();
        let mut peak = start;
        let mut growth = 0;
        let mut cap = stack.capacity();
        let mut marks = 0;
        let mut sparse = 0;"""),
    ("let key = 3 * i + mode;", " marks += 1;"),
    ("children(self, i, mode, skip, |j, m| stack.push((j, m)));", """
            peak = peak.max(stack.len());
            growth += (stack.capacity() != cap) as usize;
            cap = stack.capacity();"""),
]:
    assert s.count(prefix) == 1
    s = s.replace(prefix, prefix + insert)
s = s.replace("if seen.len() > cutoff", "sparse += 1; if seen.len() > cutoff")
s = s.replace("        #[cfg(test)]\n        if let Some(t) = trace {", """
        eprintln!("DFS {start} {peak} {growth} {marks} {sparse} {cutoff}");
        #[cfg(test)]
        if let Some(t) = trace {""")
p.write_text(s)
