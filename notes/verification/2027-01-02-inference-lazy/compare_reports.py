"""Summarize three reports from the standalone release worker."""
from pathlib import Path
import sys


def reports(directory, build):
    out = {}
    for group in ("reports", "limits", "mix"):
        for line in (directory / f"{build}.{group}").read_text().splitlines():
            file, mode, value = line.split(" ", 2)
            assert mode not in out.setdefault(file, {})
            out[file][mode] = value
    assert len(out) == 115
    assert all(set(row) == {"check", "script", "cps"} for row in out.values())
    return out


directory = Path(sys.argv[1])
base = reports(directory, "before")
print("build,inputs,checks_differ,script_differ,cps_differ,any_differ,limit_differ,mix_edge_differ")
for build in ("scan", "index", "relay", "fixed"):
    candidate = reports(directory, build)
    assert base.keys() == candidate.keys()
    diff = [file for file in base if base[file] != candidate[file]]
    print(build, len(base),
          *(sum(base[f][m] != candidate[f][m] for f in base) for m in ["check", "script", "cps"]),
          len(diff), sum(f.startswith("limit") for f in diff),
          sum(f.startswith("mix_edge_") for f in diff), sep=",")
