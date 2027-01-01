"""Check all reports verbatim and summarize observation totals by depth."""
from collections import defaultdict
from pathlib import Path
import re
import sys

d = Path(sys.argv[1])
columns = ["requests", "resumes", "captures", "forwarded", "saved_registers"]
print("build", "depth", "ok", "depth_errors", *columns, sep="\t")
answers = []
for build, old, new in [("plain", "after", "normal"), ("jit", "before", "latest")]:
    data = (d / old / "reports.tsv").read_bytes()
    assert data == (d / new / "reports.tsv").read_bytes(), build
    cases = defaultdict(dict)
    for row in data.decode().splitlines():
        name, depth, result, observed = row.split("\t")
        assert name not in cases[int(depth)]
        if result.startswith("Ok("):
            assert observed.startswith("Ok((" + result[3:-1] + ", Report {"), (name, depth)
        else:
            assert result == observed == "Err(Depth)", (name, depth, result)
        cases[int(depth)][name] = result, observed
    assert sorted(cases) == [0, 1, 2, 8, 65536]
    for depth, runs in sorted(cases.items()):
        assert len(runs) == 163
        success = sum(result.startswith("Ok(") for result, _ in runs.values())
        counts = [sum(int(x) for _, report in runs.values()
                      for x in re.findall(r"\b" + k + r": (\d+)", report)) for k in columns]
        print(build, depth, success, len(runs) - success, *counts, sep="\t")
    answers.append({(depth, name): answer for depth, runs in cases.items()
                    for name, (answer, _) in runs.items()})
assert answers[0] == answers[1]
