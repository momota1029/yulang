"""Check single-use savings separately from multi-use and direct controls."""
import csv
from pathlib import Path
import sys

where = Path(sys.argv[1])


def rows(version):
    with (where / (version + ".tsv")).open() as f:
        return {r["case"]: {k: int(v) for k, v in r.items() if k != "case"}
                for r in csv.DictReader(f, delimiter="\t")}


old, new = rows("old"), rows("new")
assert old.keys() == new.keys() and len(new) == 27
forwarded = []
for name, after in new.items():
    before = old[name]
    for k in ("resumes", "requests", "forwarded"):
        assert before[k] == after[k], (name, k)
    if name.startswith("h_twice"):
        assert before["resumes"] == 8192 and before["captures"] == 4096
        assert after["captures"] == 4096 and after["shallow"] == 0
    elif name.startswith("h_") and name != "h_direct":
        assert before["captures"] == before["resumes"] == after["shallow"] == 4096, name
        assert after["captures"] == after["saved"] == after["restored"] == 0, name
        forwarded.append(name)
    else:
        assert before == after, name
assert len(forwarded) == 10
for metric in ("resumes", "captures", "saved", "restored"):
    print(metric, *(sum(rows[name][metric] for name in forwarded) for rows in (old, new)))
