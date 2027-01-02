"""Check reference outcomes and retain the individual observations for small examples."""

import csv
import sys
from pathlib import Path

from extract import FLAGS

p = Path(sys.argv[1])
errors = {
    "cut": ("163..201", "InconsistentTypes"),
    "incompatible": ("74..76", "InconsistentTypes"),
    "weak": ("42..68", "Branch(Inconsistent)"),
    "unhandled": ("13..19", "Unhandled("),
    "reversed": ("148..159", "InconsistentTypes"),
}
names = []
for line in (p / "base.focus").read_text().splitlines():
    name, result = line.split(".yu ", 1)
    if name in errors:
        pos, cause = errors[name]
        assert result.startswith("Err(") and f"range: {pos}, cause: {cause}" in result
    else:
        assert result.startswith("Ok(")
    names.append(name)
assert len(names) == 14 and set(errors) <= set(names)
calls = []
for line in (p / "trial.details").read_text().splitlines():
    if line.startswith("case "):
        name = names[int(line.split()[-1])]
        bodies = {}
    if line.startswith("body "):
        parts = line.split()
        bodies[int(parts[1])] = parts[-3]
    if line.startswith("region "):
        _, i, prior, reason, named, shift, risk, old, reads, writes, fixed, *_ = (
            line.split()
        )
        flags = [f for j, f in enumerate(FLAGS) if int(risk) & (1 << j)]
        calls.append(
            [
                name,
                i,
                prior,
                reason,
                named,
                shift,
                reads,
                writes,
                fixed,
                "|".join(flags),
                "",
            ]
        )
    if line.startswith("visit "):
        fields = line.split()
        for row in reversed(calls):
            if row[0] == name and row[1] == fields[1]:
                row[-1] = bodies[int(fields[3])]
                break
assert calls
with (p / "fixtures.csv").open("w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(
        [
            "file",
            "id",
            "prior",
            "reason",
            "named",
            "shift",
            "read",
            "write",
            "fixed",
            "flags",
            "body",
        ]
    )
    out.writerows(calls)

# A prior hit, including one with no unbound slots or visible side
# effects, does not justify reusing old payloads.
repeat = [r for r in calls if r[0] == "repeat" and r[-1] == "contains"]
assert [r[4] for r in repeat] == ["cold", "match", "match", "match", "literal"]
assert all(r[7:10] == ["0", "0", ""] for r in repeat)
assert [r[4] for r in calls if r[0] == "alias" and r[-1] == "put"] == [
    "cold",
    "alias",
    "match",
    "alias",
]
