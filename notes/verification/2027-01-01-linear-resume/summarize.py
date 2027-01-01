"""Check raw depth/selection data without committing thousands of repeated triples."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import re
import sys

d = Path(sys.argv[1])
expected = (d / "before/results.tsv").read_bytes()
for version in ("latest", "after", "normal"):
    assert (d / version / "results.tsv").read_bytes() == expected
for left, right in [("before", "after"), ("normal", "latest")]:
    assert (d / left / "probe.tsv").read_bytes() == (d / right / "probe.tsv").read_bytes()
print("depth", "ok", "depth_errors", "requests", "resumes", "forwarded", "sha256", sep="\t")
for depth in ("0", "1", "2", "8", "65536"):
    cases, digest = set(), sha256()
    counts = Counter()
    for line in expected.splitlines(keepends=True):
        name, limit, ordinary, events = line.decode().rstrip("\n").split("\t")
        if limit != depth:
            continue
        digest.update(line)
        assert name not in cases
        cases.add(name)
        if ordinary.startswith("Ok("):
            match = re.match(r'Ok\(\((\d+), (\d+), (\d+), \[', events)
            assert match
            counts["ok"] += 1
            for key, value in zip(("requests", "resumes", "forwarded"), match.groups()):
                counts[key] += int(value)
        else:
            assert ordinary == events == "Err(Depth)"
            counts["depth"] += 1
    assert len(cases) == 177
    print(depth, *(counts[k] for k in ("ok", "depth", "requests", "resumes", "forwarded")),
          digest.hexdigest(), sep="\t")
