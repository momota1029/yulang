#!/usr/bin/env python3
"""Strictly rebuild C650 using the hash-verified C649 audit closure."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

snapshot, cache, output = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
source = snapshot / "lean"
objects = output / "objects"
logs = output / "logs"
logs.mkdir(parents=True)
lean = ["elan", "run", "leanprover/lean4:v4.35.0", "lean"]
flags = [f"--root={source}", "-j", "1", "--trust=0", "-DwarningAsError=true"]
env = dict(os.environ, LEAN_PATH=str(objects), TMPDIR=str(output), TMP=str(output), TEMP=str(output))
version = subprocess.check_output(lean + ["--version"], env=env, text=True).strip()
assert "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
print(version, flush=True)

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

sources = {}
parts = {}
for row in (cache / "manifest.tsv").read_text().splitlines():
    kind, digest, name = row.split("\t")
    path = Path(name)
    if kind == "object":
        module = path.with_name(path.name.split(".olean")[0] + ".lean")
        parts.setdefault(module, {})[path] = digest
    else:
        sources[path] = digest

imports = re.compile(r"^(?:(?:public|private|meta) )*import\s+([\w.]+)", re.M)
roots = sorted((source / "Audit").glob("I133C650*.lean"))
assert len(roots) == 5
order = {}

def visit(path):
    if path in order:
        return
    for name in imports.findall((source / path).read_text()):
        parent = Path(*name.split(".")).with_suffix(".lean")
        if (source / parent).is_file():
            visit(parent)
        else:
            assert name.split(".")[0] in {"Init", "Lean", "Std"}, name
    order[path] = None

for root in roots:
    visit(root.relative_to(source))

def run(args, log):
    with (logs / log).open("wb") as stream:
        subprocess.run(lean + flags + args, cwd=source, env=env,
                       stdout=stream, stderr=subprocess.STDOUT, check=True)

new = []
reused = 0
for path in order:
    primary = path.with_suffix(".olean")
    target = objects / primary
    target.parent.mkdir(parents=True, exist_ok=True)
    if "I133" in path.name:
        new.append(path)
        run(["-o", str(target), str(path)], path.stem + ".build.txt")
        print(f"PASS strict build {path}", flush=True)
        continue
    assert sources[path] == sha(source / path), path
    expected = parts[path]
    assert primary in expected
    cache_root = cache / "objects"
    actual = {(cache_root / primary).parent.joinpath(p.name).relative_to(cache_root)
              for p in (cache_root / primary).parent.glob(primary.name + "*")}
    assert actual == set(expected), path
    for part, digest in expected.items():
        assert sha(cache_root / part) == digest, part
        shutil.copyfile(cache_root / part, objects / part)
        assert sha(objects / part) == digest, part
    reused += 1
print(f"PASS {len(order)} modules in closure, {reused} verified cached, {len(new)} rebuilt")

# Include every rebuilt source. Erase nested Lean block comments, line comments
# and string literals so the prohibition applies to syntax in the source.
tokens = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\b(?:sorry|admit|sorryAx|native_decide)\b')
for path in new:
    raw = (source / path).read_text()
    depth = 0
    offset = 0
    while offset < len(raw):
        if depth:
            if raw.startswith("/-", offset):
                depth += 1
                offset += 2
            elif raw.startswith("-/", offset):
                depth -= 1
                offset += 2
            else:
                offset += 1
        else:
            match = tokens.search(raw, offset)
            if match is None:
                break
            token = match.group()
            offset = match.end()
            if token == "/-":
                depth = 1
            else:
                assert token not in {"sorry", "admit", "sorryAx", "native_decide"}, (path, match.start())

fixtures = str(snapshot / "notes/design/i133-c650/fixtures")
old_fixtures = str(snapshot / "notes/design/i131-c648/fixtures")
for name, args in [("Proof", []), ("Literal", [fixtures]), ("Runtime", [fixtures]),
                   ("Compatibility", [old_fixtures]), ("Matrix", [fixtures])]:
    path = "Audit/I133C650" + name + ".lean"
    run((["--run", path] + args) if args else [path], name + ".txt")

allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, count in [("Proof", 24), ("Literal", 9)]:
    lines = (logs / (name + ".txt")).read_text()
    axiom_sets = re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms", lines)
    assert len(axiom_sets) == count, (name, axiom_sets)
    assert all({a.strip() for a in group.split(",") if a.strip()} <= allowed for group in axiom_sets)
    if name == "Literal":
        assert "PASS exact original UTF-8 audit bytes meet the typed application's scan premise" in lines
    print(f"PASS {name}: {count} declarations with only standard axioms")

for name, count in [("Runtime", 87), ("Compatibility", 19)]:
    lines = (logs / (name + ".txt")).read_text().splitlines()
    assert len(lines) == count and all(line.startswith("PASS ") for line in lines), (name, lines)
    print(f"PASS {name}: {count} checks")
assert (logs / "Matrix.txt").read_text().splitlines() == ["PASS 84 full source-bundle matrix cases"]
print("PASS 84 full source-bundle matrix cases")
