#!/usr/bin/env python3
"""Compare both freeze manifests and every earlier proof/source Git entry."""
import subprocess

previous = "d5056f6d10c46ebff57485a22861d21cd85b391d"
freeze = "0ed6a3d1097a3c72bc882aa1e5fd3959edd36933"
proof = "3147c041afe4d1e14185cd216c995f2c3d99dd4a"
evidence = "56712aa6c"
tip = "b14bd0375b5e862d35ba4d0ad26191a961ab1553"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def tree(ref):
    return dict(row.split("\t", 1)[::-1] for row in git(
        "ls-tree", "-r", ref, "--", "lean", "spec", "notes/design", "notes/handoff"
    ).splitlines())

def manifest(ref, path):
    return {p: blob for blob, p in (line.split(maxsplit=1) for line in
            git("show", f"{ref}:{path}").splitlines())}

old_manifest = "notes/design/i131-c648/freeze-files.txt"
new_manifest = "notes/design/i133-c650/freeze-files.txt"
old = manifest(previous, old_manifest)
new = manifest(freeze, new_manifest)
assert len(old) == 47 and len(new) == 28
goal = "lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Goal648.lean"
assert old[goal] == "2cf4216d67ec1390cdc06cd261fb48d4b47bfdd3"
goal = "lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I133Goal650.lean"
assert new[goal] == "de2acc5ab8272efbfc5c0adf1b68239bc5efe2d5"
assert "def ScopedLoadedMethodStaticI133650 : Prop" in git("show", f"{freeze}:{goal}")

baseline = tree(previous)
# These import/README aggregators register new files. All earlier actual
# modules, tests, refutations, spec and design/handoff files are compared.
for path in ["lean/Audit.lean", "lean/Yulang.lean", "lean/README.md"]:
    del baseline[path]
revisions = git("rev-list", "--reverse", "--ancestry-path", f"{previous}..{tip}").splitlines()
assert all(git("rev-parse", ref) in revisions for ref in (freeze, proof, evidence, tip))
tree_at_freeze = tree(freeze)
for index, rev in enumerate(revisions):
    observed = tree(rev)
    for path, item in baseline.items():
        assert observed.get(path) == item, (rev, path, item, observed.get(path))
    for path, blob in old.items():
        assert observed.get(path) == f"100644 blob {blob}", (rev, path)
    if index >= revisions.index(freeze):
        assert observed[new_manifest] == tree_at_freeze[new_manifest], (rev, new_manifest)
        for path, blob in new.items():
            assert observed.get(path) == f"100644 blob {blob}", (rev, path)
print(f"PASS {len(baseline)} earlier paths and 47 C648 paths across {len(revisions)} C650 revisions")
print(f"PASS {len(new)} C650 paths and their manifest since freeze; C650 goal {new[goal]}")
