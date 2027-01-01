"""Observe solved schemes in a disposable git archive of the pinned revision."""
import sys
from pathlib import Path


def replace(path, key, body):
    text = path.read_text()
    if text.count(key) != 1:
        raise ValueError(f"unexpected anchor in {path}: {key!r}")
    path.write_text(text.replace(key, body))


root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError("expected a git archive outside all worktrees")
script = root / "crates/yu-core/src/effect/nominal/syntax/script"
rows = script / "rows.rs"
symbolic = script / "rows/source/symbolic.rs"
cache = script / "rows/opening_program.rs"
probe = script / "rows/cooccurrence.rs"
# Reuse just the metadata exclusions, without touching the opening cache.
guard = symbolic.read_text().split(
    "fn substitution(&self, n: usize) -> Option<&matched::Relation> {", 1
)[1].split("let relation = self.program.relation(self, n)?;", 1)[0]
with probe.open("x") as out:
    out.write(Path(__file__).with_name("probe.rs").read_text())
    out.write("impl Scheme { fn probe_guard(&self) -> Option<()> {" + guard + "Some(()) } }\n")

key = "pub(super) struct Cache {"
replace(cache, key, key + "\n    pub(super) profile: OnceLock<usize>,")
replace(rows, "mod matched;", "mod matched;\nmod cooccurrence;")
replace(rows, "self.stored.note(&scheme);\n                            let _ = f.inferred.set(scheme);",
        """self.stored.note(&scheme);
                            if f.inferred.set(scheme).is_ok() {
                                cooccurrence::observe("publish", f.inferred.get().unwrap(), 0);
                            }""")
replace(rows, "    fn open_target(\n", """    fn open_target(
        &self, g: &mut Graph, preserve_boundary: bool, site: Option<&Node>, direct: usize,
    ) -> CallTarget {
        let before = g.next_port();
        let result = self.counted_open_target(g, preserve_boundary, site, direct);
        cooccurrence::observe("open", self, g.next_port() - before);
        result
    }

    fn counted_open_target(
""")
key = "if let (Some(seen), Some(to)) = (&mut s.schedule.observed, self.target) {"
replace(symbolic, key, 'super::super::cooccurrence::observe("symbolic", &self.scheme, 0);\n        ' + key)
