"""Audit statement history and the frozen proposition's transitive source imports."""
from pathlib import Path
import re
import subprocess

repo = Path("/home/momota1029/yulang")
source = Path(__file__).resolve().parent / "snapshot" / "lean"
frozen = "f4d862dad"
strict = "9336f7605"
seal = "0109d8750"
prefix = "GeneralDeclarativeI65I74SurfaceA2"


def git(*args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def closure(root):
    visited = set()
    pending = [root]
    while pending:
        module = pending.pop()
        path = module_path(module)
        if path in visited or not (source / path).is_file():
            continue
        visited.add(path)
        for match in re.finditer(r"^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)",
                                 (source / path).read_text(), re.M):
            pending.extend(match[1].split("--", 1)[0].split())
    return {"lean/" + path.as_posix() for path in visited}


for rev, suffix in [(frozen, "I116594"), (strict, "S5CanonicalBoundary610")]:
    path = f"lean/Yulang/{prefix}{suffix}.lean"
    print(f"{path}:")
    for ref in [rev, seal, "refs/fuzukue/watch/work/dots-main"]:
        print(f"  {git('rev-parse', ref)} blob {git('rev-parse', ref + ':' + path)}")

frozen_paths = closure(f"Yulang.{prefix}I116594")
touched = set(git("diff", "--name-only", frozen, seal, "--", "lean").splitlines())
print(f"Frozen proposition closure: {len(frozen_paths)} repo modules")
print("Changed closure sources from freeze to C610:", sorted(frozen_paths & touched))
proof_changes = git("diff", "--name-only", "485fd3355", seal, "--", "lean").splitlines()
print(f"C610 source additions or edits: {len(proof_changes)}")
for file in proof_changes:
    if file in {"lean/Yulang.lean", "lean/Audit.lean"}:
        continue
    for number, line in enumerate((source.parent / file).read_text().splitlines(), start=1):
        if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", line):
            print(f"{file}:{number}: {line}")
print("Finished source scan; #print axioms supplies the transitive trust audit.")
