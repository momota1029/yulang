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
assert old.keys() == new.keys() and len(new) == 40
routes = []
for name, after in new.items():
    before = old[name]
    for k in ("resumes", "requests", "forwarded"):
        assert before[k] == after[k], (name, k)
    if name == "forward" and sys.argv[2:] not in (["initial"], ["second"]):
        assert before["captures"] == 8192 and after["captures"] == 4096
        assert before["saved"] == 16384 and after["saved"] == 8192
        assert before["restored"] == after["restored"] == 8192
        assert after["forwarded"] == 4096
        continue
    if not name.startswith("r_"):
        assert before == after, name
        continue
    routes.append(name)
    mixed = name in ("r_mixed", "r_recursive_mixed")
    saved = 16 if mixed else 0
    assert before["captures"] == (768 if name == "r_choice" else 1024), name
    assert after["requests"] == 1024
    assert after["captures"] == saved, name
    assert after["shallow"] == (512 if name == "r_stop" else 1024 - saved), name
    assert after["saved"] == 2 * saved and after["restored"] == 4 * saved, name
assert len(routes) == 13
for metric in ("requests", "resumes", "captures", "shallow", "saved", "restored"):
    print(metric, *(sum(rows[name][metric] for name in routes) for rows in (old, new)))
