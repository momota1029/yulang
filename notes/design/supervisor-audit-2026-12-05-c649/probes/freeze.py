#!/usr/bin/env python3
"""Check every frozen path across the C648/C649 ancestry."""
from pathlib import Path
import subprocess

freeze = "26fcadd7fe91d34473558e80cafeb562cb26a7f9"
lemmas = "2acd7e8d6a47ef8d02db58783aad78a9c1904f6a"
proof = "ddb033b3bcc8d2582fd11a78dc3a7c7c84c13e3f"
certificates = "43363cfd86c9269377b8caabf5232080866c00e5"
handoffs = "d5056f6d10c46ebff57485a22861d21cd85b391d"
goal = "lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Goal648.lean"
goal_blob = "2cf4216d67ec1390cdc06cd261fb48d4b47bfdd3"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def tree(rev):
    files = {}
    for row in git("ls-tree", "-r", rev, "--", "lean", "notes/design", "notes/handoff", "spec").splitlines():
        entry, path = row.split("\t", 1)
        files[path] = entry
    return files

manifest_file = "notes/design/i131-c648/freeze-files.txt"
manifest = dict((path, blob) for blob, path in (
    line.split(maxsplit=1) for line in git("cat-file", "blob", f"{lemmas}:{manifest_file}").splitlines()
))
assert len(manifest) == 47 and manifest[goal] == goal_blob
lineage = [freeze, *git("rev-list", "--reverse", "--ancestry-path", f"{freeze}..{handoffs}").splitlines()]
assert all(rev in lineage for rev in (lemmas, proof, certificates, handoffs))
baseline = tree(f"{freeze}^")
# The handoff heartbeat mirror was edited and restored within C649.
baseline.pop("notes/handoff/dots-heartbeat.md", None)
# Pre-freeze I-131 drafts are covered by the final 47-path manifest instead.
for path in manifest:
    baseline.pop(path, None)
for rev in lineage:
    current = tree(rev)
    for path, old in baseline.items():
        assert current.get(path) == old, (rev, path, old, current.get(path))
    for path, blob in manifest.items():
        assert current[path] == f"100644 blob {blob}", (rev, path, blob, current[path])

for path in ("dots-cycle-648.md", "dots-cycle-649.md"):
    print(git("rev-parse", f"{handoffs}:notes/handoff/{path}"), Path(path).name)
print(f"PASS {len(manifest)} frozen paths across {len(lineage)} revisions; {len(baseline)} earlier paths unchanged")
print(f"PASS goal blob {goal_blob}")
