"""Tag nested scopes in the private single-threaded check_at harness only."""
from pathlib import Path
import re
import sys

scopes = [
    ("modules/infix", "surface_at"),
    ("script", "link_script compile_body"),
    ("script/rows", "solve_with"),
    ("script/rows/source", "check_expression check_function_field solve_component"),
    ("script/rows/source/recollect", "collect"),
    ("script/rows/stored", "solve"),
    ("script/rows/graph", "solve_inner prepare_shapes finish_values_from route_rows check_bounds"),
    ("script/rows/graph/operators", "resolve_operators"),
    ("script/rows/graph/frontier", "discharge"),
    ("script/rows/graph/upper_delta", "resume"),
    ("script/rows/graph/upper", "start_upper"),
    ("script/rows/graph/sites", "snapshot"),
    ("script/rows/graph", "resolve_writes"),
    ("script/rows/source", "apply"),
]
names = [n for _, fs in scopes for n in fs.split()]


def mark(root):
    if any((p / ".git").exists() for p in (root, *root.parents)):
        raise ValueError("use a private git archive outside every worktree")
    src = root / "crates/yu-core/src"
    for file, functions in scopes:
        path = src / "effect/nominal/syntax" / (file + ".rs")
        s = path.read_text()
        for name in functions.split():
            starts = list(re.finditer(r"\bfn " + name + r"[(<]", s))
            if len(starts) != 1:
                raise ValueError((file, name, len(starts)))
            start = s.index("{", starts[0].end()) + 1
            decl = f"\n    let _sample_scope = crate::profile_scopes::enter({names.index(name)});"
            s = s[:start] + decl + s[start:]
        path.write_text(s)
    with (src / "lib.rs").open("a") as f:
        f.write("""
pub mod profile_scopes {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    pub static ACTIVE: AtomicUsize = AtomicUsize::new(0);
    pub struct Saved(usize);
    #[inline]
    pub fn enter(bit: u32) -> Saved {
        let old = ACTIVE.load(Relaxed);
        ACTIVE.store(old | (1 << bit), Relaxed);
        Saved(old)
    }
    impl Drop for Saved {
        #[inline]
        fn drop(&mut self) { ACTIVE.store(self.0, Relaxed); }
    }
}
""")


if __name__ == "__main__":
    mark(Path(sys.argv[1]).resolve(strict=True))
