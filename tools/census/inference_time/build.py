"""Build the two instrumented CLI frontends in disposable clean worktrees."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
SCRIPT = "effect/nominal/syntax/script"


def instrument(src, original):
    def write(path, data):
        if path not in original:
            original[path] = path.read_bytes() if path.exists() else None
        path.write_text(data)

    def after(name, marker, statement):
        path = src / (name + ".rs")
        text = path.read_text()
        if text.count(marker) != 1:
            raise ValueError((path, marker))
        write(path, text.replace(marker, marker + "\n" + statement))

    def timer(name, marker, phase):
        after(name, marker, f"let _phase = crate::census_probe::enter(crate::census_probe::Phase::{phase});")

    write(src / "census_probe.rs", (HERE / "probe.rs").read_text())
    write(src.parent / "examples/census_time.rs", (HERE / "runner.rs").read_text())
    after("lib", "pub mod effect;", "pub mod census_probe;")
    script = src / (SCRIPT + ".rs")
    source = script.read_text()
    # Start after the alias table is installed in each supported frontend.
    # A linked entry takes its already resolved table, while the unlinked
    # arm collects its own aliases. The match must end before timing starts.
    starts = ("super::aliases::Aliases::collect(&root)?;",
              "super::aliases::Aliases::collect_script(&root)?;",
              "None => super::aliases::Aliases::collect_script(&root)?,\n        };")
    markers = [marker for marker in starts for _ in range(source.count(marker))]
    if len(markers) != 1:
        raise ValueError((script, "expected exactly one completed alias setup", starts))
    start, = markers
    if "self.ordered_program(" in source:
        timer(SCRIPT, start, "Ordered")
        timer(SCRIPT, "Err(e) => return Err(e),\n        };\n        let mut d = self.driver()?;", "General")
    else:
        timer(SCRIPT, start, "General")
    timer(SCRIPT + "/rows/defaults", "pub fn solve(&mut self) -> Option<bool> {", "Open")
    # Both revisions display the public types in exports::finish. The
    # unified projection no longer reads the compiled Program.
    finishes = ("mut report: Option<&mut Types>,\n) -> Vec<(String, Arc<Scheme>)> {",
                "mut report: Option<&mut Types>,\n    deferred: bool,\n) -> Signatures {",
                "code: &Program,\n) {")
    exports = (src / (SCRIPT + "/exports.rs")).read_text()
    markers = [marker for marker in finishes for _ in range(exports.count(marker))]
    if len(markers) != 1:
        raise ValueError((SCRIPT + "/exports", "expected one public type display entry", finishes))
    timer(SCRIPT + "/exports", markers[0], "Display")
    timer("recursive/branch/infer", ") -> Result<Vec<Profile>, Diagnostic> {", "Closed")
    timer("recursive/branch/compile", "rows.truncate(code.len());", "Link")
    for i, signature in enumerate([
        "require(&mut self, i: Id, b: Bound)",
        "flow(&mut self, from: Id, to: Id)",
        "include(&mut self, from: Id, to: Id)",
        "emit(&mut self, op: Operation, to: Id)",
        "edge(&mut self, from: usize, to: usize)",
        "require(&mut self, i: usize, upper: Union)",
    ]):
        name = SCRIPT + "/rows/graph" if i < 4 else "recursive/branch/infer"
        after(name, "pub fn " + signature + " {", f"crate::census_probe::count({i});")


def build(rev, target, out, *, instrument_source=instrument):
    commit = subprocess.check_output(["git", "rev-parse", "--verify", rev + "^{commit}"],
                                     cwd=REPO, text=True).strip()
    directory = Path(tempfile.mkdtemp(prefix="yu-census-"))
    subprocess.run(["git", "worktree", "add", "--detach", directory, commit], cwd=REPO, check=True)
    original = {}
    try:
        instrument_source(directory / "crates/yu-core/src", original)
        subprocess.run(["cargo", "build", "--locked", "--offline", "--release", "-j3",
                        "--features", "syntax", "-p", "yu-core", "--example", "census_time"],
                       env={**os.environ, "CARGO_TARGET_DIR": str(target)}, cwd=directory, check=True)
        shutil.copy2(target / "release/examples/census_time", out)
        out.with_suffix(".commit").write_text(commit + "\n")
    finally:
        for path, previous in original.items():
            if previous is None:
                path.unlink(missing_ok=True)
            else:
                path.write_bytes(previous)
        subprocess.run(["git", "worktree", "remove", directory], cwd=REPO, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("candidate")
    parser.add_argument("--base", default="301c0cfdf")
    args = parser.parse_args()
    directory = args.output.resolve()
    directory.mkdir(exist_ok=True, parents=True)
    for name, revision in [("base", args.base), ("candidate", args.candidate)]:
        build(revision, directory / "build", directory / name)
