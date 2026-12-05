#!/usr/bin/env python3
"""Byte-check the three original pieces and the independent audit bundle."""
from pathlib import Path
import hashlib
import subprocess

ref = "3eafe19bbbd50fc612215c9a15df8be02a679d47"
prefix = "notes/design/supervisor-audit-2026-12-05-c649/fixtures/"
dst = Path(__file__).resolve().parent / "fixtures"
raw = {}
for name in ["caller.yu", "left.yu", "invalid-private-unary.yu", "release.yu"]:
    expected = subprocess.check_output(["git", "show", ref + ":" + prefix + name])
    assert (dst / name).read_bytes() == expected, name
    raw[name] = expected
    print("PASS exact supervisor fixture", name, hashlib.sha256(expected).hexdigest())
assemblies = {
    "audit-entry.yu": b"mod left;\n\nmod release;\n\n" + raw["caller.yu"],
    "audit-unloaded.yu": b"mod left;\n\n" + raw["caller.yu"],
}
for name, expected in assemblies.items():
    assert (dst / name).read_bytes() == expected, name
    print("PASS exact entry assembly", name, hashlib.sha256(expected).hexdigest())
