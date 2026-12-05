#!/usr/bin/env python3
"""Build the C649 replay closure using only verified earlier Lean objects."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("snapshot", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--cache", type=Path)
args = parser.parse_args()
source = args.snapshot.resolve() / "lean"
output = args.output.resolve()
output.mkdir(parents=True)
objects = output / "objects"
lean = ["elan", "run", "leanprover/lean4:v4.35.0", "lean"]
flags = [f"--root={source}", "-j", "1", "--trust=0", "-DwarningAsError=true"]
env = dict(os.environ, LEAN_PATH=str(objects), TMPDIR=str(output), TMP=str(output), TEMP=str(output))
version = subprocess.check_output(lean + ["--version"], cwd=source, env=env, text=True)
if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
    raise SystemExit(version)
print(version.strip(), flush=True)

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

imports = re.compile(r"^(?:public |private |meta )*import\s+([\w.]+)", re.M)
dependency_order = {}

def visit(path):
    if path in dependency_order:
        return
    names = imports.findall((source / path).read_text())
    parents = [Path(*name.split(".")).with_suffix(".lean") for name in names]
    local = [parent for parent in parents if (source / parent).is_file()]
    for parent in local:
        visit(parent)
    dependency_order[path] = local

for pattern in (
    "Yulang/*I131*648.lean", "Yulang/*I131*649.lean", "Audit/I131C64*.lean",
    "Audit/I132C646Runtime.lean", "Audit/I130C645Runtime.lean",
    "Audit/I125C642ScopeRuntime.lean", "Audit/I125C643KnownRuntime.lean",
    "Audit/I126C635Runtime.lean", "Audit/I127C640Runtime.lean",
):
    roots = sorted(source.glob(pattern))
    if not roots:
        raise SystemExit(f"no roots for {pattern}")
    for root in roots:
        visit(root.relative_to(source))

cached_sources = {}
cached_parts = {}
if args.cache:
    for line in (args.cache / "manifest.tsv").read_text().splitlines():
        kind, digest, name = line.split("\t")
        path = Path(name)
        if kind == "object":
            module = path.with_name(path.name.split(".olean")[0] + ".lean")
            cached_parts.setdefault(module, {})[path] = digest
        else:
            cached_sources[path] = digest

reused = set()
with (output / "manifest.tsv").open("w") as manifest, (output / "strict.log").open("wb") as log:
    for path, parents in dependency_order.items():
        digest = sha(source / path)
        primary = path.with_suffix(".olean")
        target = objects / primary
        target.parent.mkdir(exist_ok=True, parents=True)
        parts = cached_parts.get(path, {})
        if ("I131" not in path.name and primary in parts and
                cached_sources.get(path) == digest and all(p in reused for p in parents)):
            cache_root = args.cache / "objects"
            existing = {p.relative_to(cache_root)
                        for p in (cache_root / primary).parent.glob(primary.name + "*")}
            if existing != set(parts):
                raise SystemExit(f"unmanifested object parts for {path}")
            for part, expected in parts.items():
                old = cache_root / part
                if sha(old) != expected:
                    raise SystemExit(f"cache digest mismatch: {old}")
                new = objects / part
                shutil.copyfile(old, new)
                if sha(new) != expected:
                    raise SystemExit(f"copy digest mismatch: {new}")
            reused.add(path)
            origin = "reused"
        else:
            origin = "built"
            print(f"strict build {path}", flush=True)
            log.write(f"strict build {path}\n".encode())
            log.flush()
            result = subprocess.run(lean + flags + ["-o", str(target), str(source / path)],
                                    stdout=log, stderr=subprocess.STDOUT, env=env, cwd=source)
            if result.returncode:
                raise SystemExit(f"Lean exit {result.returncode} for {path}, see {output}/strict.log")
        for part in sorted(target.parent.glob(target.name + "*")):
            manifest.write(f"object\t{sha(part)}\t{part.relative_to(objects)}\n")
        manifest.write(f"{origin}\t{digest}\t{path}\n")

print(f"{len(dependency_order)} project modules, {len(reused)} verified cached, "
      f"{len(dependency_order) - len(reused)} rebuilt")
