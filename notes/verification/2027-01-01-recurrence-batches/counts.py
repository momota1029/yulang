"""Compare observable traffic. Report implementation counters separately."""
import csv
from pathlib import Path
import sys

where = Path(sys.argv[1])


def rows(version):
    with (where / (version + ".tsv")).open() as f:
        return {r["case"]: {k: int(v) for k, v in r.items() if k != "case"}
                for r in csv.DictReader(f, delimiter="\t")}


old, new = rows("old"), rows("new")
assert old.keys() == new.keys() and len(new) == 52
for name, before in old.items():
    after = new[name]
    for metric in ("requests", "resumes", "forwarded"):
        assert before[metric] == after[metric], (name, metric, before, after)

for group, prefix, count in [("ordinary", "b_plain", 5), ("effect", "b_eff", 7)]:
    names = [name for name in old if name.startswith(prefix)]
    assert len(names) == count
    for metric in ("requests", "resumes", "captures", "shallow", "saved", "restored"):
        print(group, metric, *(sum(data[name][metric] for name in names) for data in (old, new)))
