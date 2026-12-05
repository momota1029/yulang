#!/usr/bin/env python3
"""Strictly build the focused closure, optionally reusing the audited C643 cache."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path, help="detached C645 handoff checkout")
parser.add_argument("output", type=Path, help="new build directory")
parser.add_argument("--c643-cache", type=Path, help="C643 audit directory with inputs.tsv and objects/")
args = parser.parse_args()
source = args.checkout.resolve() / "lean"
output = args.output.resolve()
output.mkdir(parents=True)
objects = output / "objects"
lean = ["elan", "run", "leanprover/lean4:v4.35.0", "lean"]
flags = [f"--root={source}", "-j", "1", "--trust=0", "-DwarningAsError=true"]
env = dict(os.environ, LEAN_PATH=str(objects), TMPDIR=str(output), TMP=str(output), TEMP=str(output))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

imports = re.compile(r"^(?:public |private |meta )*import\s+([\w.]+)", re.M)
paths = {}
dependencies = {}
def visit(path):
    if path in dependencies:
        return
    text = (source / path).read_text()
    parents = [Path(*name.split(".")).with_suffix(".lean") for name in imports.findall(text)]
    dependencies[path] = sorted({parent for parent in parents if (source / parent).is_file()})
    for parent in dependencies[path]:
        visit(parent)
    paths[path] = hashlib.sha256((source / path).read_bytes()).hexdigest()

for pattern in ["Yulang/*I130*645.lean", "Audit/I130C645*.lean",
                "Audit/I125C643KnownRuntime.lean", "Audit/I126C635Runtime.lean",
                "Audit/I127C640Runtime.lean"]:
    roots = sorted(source.glob(pattern))
    if not roots:
        sys.exit(f"no modules match {pattern}")
    for root in roots:
        visit(root.relative_to(source))

cache = {}
if args.c643_cache:
    for line in (args.c643_cache / "inputs.tsv").read_text().splitlines():
        digest, path = line.split("\t")
        cache[Path(path)] = digest

subprocess.run(lean + ["--version"], check=True, env=env, cwd=source)
reused = set()
built = 0
with (output / "manifest.tsv").open("w") as manifest, (output / "strict.log").open("wb") as log:
    for path, digest in paths.items():
        target = (objects / path).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        if cache.get(path) == digest and all(p in reused for p in dependencies[path]):
            old = (args.c643_cache / "objects" / path).with_suffix(".olean")
            if old.is_file():
                for part in sorted(old.parent.glob(old.name + "*")):
                    dest = target.parent / part.name
                    wanted = sha(part)
                    shutil.copyfile(part, dest)
                    if sha(dest) != wanted:
                        sys.exit(f"cache copy digest mismatch: {part}")
                    manifest.write(f"object\t{wanted}\t{dest.relative_to(objects)}\n")
                reused.add(path)
        origin = "reused" if path in reused else "built"
        if origin == "built":
            print(f"strict build {path}", flush=True)
            result = subprocess.run(lean + flags + ["-o", str(target), str(source / path)],
                                    stdout=log, stderr=subprocess.STDOUT, env=env, cwd=source)
            if result.returncode:
                sys.exit(f"Lean exit {result.returncode} for {path}, see {output}/strict.log")
            built += 1
        manifest.write(f"{origin}\t{digest}\t{path}\n")
print(f"{len(paths)} project modules: {len(reused)} hash-checked cached modules, {built} built")
