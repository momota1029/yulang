#!/usr/bin/env python3
"""Audit frozen blob IDs, the old proof, and C651's public source references."""

from pathlib import Path
import re
import subprocess
import sys


dot = Path(sys.argv[1]).resolve()
c650 = "b14bd0375b5e862d35ba4d0ad26191a961ab1553"
freeze = "8521230f6296733770d30adaf7de20fc1c801b97"
proof = "f19454bcf109779f121eec81f177289cb3281e6c"
public = "e6bdab26ea1c7767eaadc4b89bbf67018ae19705"
handoff = "082b3c4ad65bcd08866828cdb2f8a27ee84416cf"
integration = "1258475ea30ce155b49846f96b4a588a854902c7"
tip = sys.argv[2] if len(sys.argv) > 2 else handoff


def git(*args):
    return subprocess.check_output(["git", "-C", dot, *args], text=True).strip()


assert git("rev-parse", "HEAD") == public
revs = git("rev-list", "--reverse", "--ancestry-path", f"{c650}..{tip}").splitlines()
assert all(rev in revs for rev in (freeze, proof, public, handoff))

manifests = [
    ("2acd7e8d6a47ef8d02db58783aad78a9c1904f6a",
     "notes/design/i131-c648/freeze-files.txt", 47),
    ("0ed6a3d1097a3c72bc882aa1e5fd3959edd36933",
     "notes/design/i133-c650/freeze-files.txt", 28),
    (freeze, "notes/design/i136-c651/freeze.txt", 10),
]
for original, manifest, count in manifests:
    rows = git("show", f"{original}:{manifest}").splitlines()
    expected = {path: blob for blob, path in (row.split(maxsplit=1) for row in rows)}
    assert len(expected) == count
    expected[manifest] = git("rev-parse", f"{original}:{manifest}")
    start = revs.index(freeze) if original == freeze else 0
    checked = revs[start:] if start else [c650, *revs]
    for rev in checked:
        observed = {
            path: meta.split()[2]
            for meta, path in (row.split("\t", 1) for row in
                               git("ls-tree", "-r", rev, "--", *expected).splitlines())
        }
        assert observed == expected, (rev, manifest,
                                      sorted(p for p in expected if expected[p] != observed.get(p)))
    print(f"PASS {manifest}: {count} frozen blobs and the manifest at {len(checked)} revisions")

c650_artifacts = (
    "notes/design/i133-c650",
    "notes/handoff/dots-cycle-650.md",
    ":(glob)lean/Audit/*650.lean",
    ":(glob)lean/Yulang/*650.lean",
)
for rev in revs:
    assert not git("diff", "--name-only", c650, rev, "--", *c650_artifacts), rev
print(f"PASS all C650 design, handoff and named Lean paths at {len(revs)} revisions")

prefix = "lean/Yulang/GeneralDeclarativeI65I74SurfaceA2"
for suffix in ("Static", "Goal", "Proof", "Unloaded", "FullInert"):
    path = f"{prefix}I133{suffix}650.lean"
    baseline = git("rev-parse", f"{c650}:{path}")
    for rev in revs:
        assert git("rev-parse", f"{rev}:{path}") == baseline, (rev, path)
    print(f"PASS C650 {suffix}: {baseline}")
for suffix in ("Goal", "Syntax", "Proof", "Inert"):
    path = f"{prefix}I136{suffix}651.lean"
    baseline = git("rev-parse", f"{public}:{path}")
    if suffix == "Proof":
        assert git("rev-parse", f"{proof}:{path}") == baseline
    print(f"PASS C651 {suffix}: {baseline}")

new = git("diff", "--name-only", "--diff-filter=A", c650, public, "--", "lean").splitlines()
assert len(new) == 11
for relative in [*new, "notes/design/i136-c651/Runtime.lean"]:
    source = git("show", f"{public}:{relative}")
    assert not re.search(r"\b(?:sorry|admit|native_decide|sorryAx)\b", source), relative
print("PASS no prohibited proof tokens in 11 new Lean modules or the dot runtime")

old_audit = "notes/design/supervisor-audit-2026-12-05-c650/README.md"
assert subprocess.run(["git", "-C", dot, "cat-file", "-e", f"{public}:{old_audit}"],
                      capture_output=True).returncode != 0
assert git("cat-file", "-t", f"{integration}:{old_audit}") == "blob"
role_spec = "spec/06-roles.md"
dot_lines = git("show", f"{public}:{role_spec}").splitlines()
integration_lines = git("show", f"{integration}:{role_spec}").splitlines()
assert dot_lines[72:75] != integration_lines[72:75]
assert "プログラムを構成するのは" in integration_lines[72]
assert "足りない method と role にない method" in integration_lines[73]
print("OBSERVED C651 README's relative links miss the C650 audit and the pinned spec text")
