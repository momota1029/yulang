"""Inspect source and probe flags at each actual construction query."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a private archive")
syntax = root / "crates/yu-core/src/effect/nominal/syntax"
p = syntax / "modules.rs"
with p.open("a") as f:
    f.write("""
impl Link {
    pub(super) fn conditions(&self, pos: usize) {
        let entry = self.entry.as_ref();
        let mutable = entry.is_some_and(|n| n.descendants_with_tokens().any(
            |t| matches!(t.kind(), K::SigilIdentifier | K::WithBodyTail)));
        eprintln!("OWNER {} {} {} {} {} {} {}", self.owners[pos],
            self.scopes[0].control_names as u8, mutable as u8, self.scopes.len(), self.programs.len(),
            self.sources.len(), self.has_chapters() as u8);
    }
}
""")
p = syntax / "script/rows/graph/casts/construction.rs"
s = p.read_text()
anchor = '        eprintln!("SEARCH'
assert s.count(anchor) == 1
p.write_text(s.replace(anchor, """
        link.conditions(uses.position);
        eprintln!("GUARDS {} {} {} {} {} {} {}", d.selections.is_some() as u8,
            d.evidence.is_some() as u8, d.cps.is_some() as u8, d.casts.is_empty() as u8,
            d.lib.standard_entry as u8, d.with_plans.borrow().len(),
            d.decisions.reference_keys.borrow().len());
""" + anchor))
