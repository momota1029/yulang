"""Ratios by input and geometric means by group, separately for each CPU/build."""
from pathlib import Path
from statistics import geometric_mean
import sys

where = Path(sys.argv[1])
print("mode", "cpu", "case", "old_ms", "new_ms", "speedup", "cpu_ratio", "first_ratio", sep="\t")
for path in sorted(where.glob("*-*/meter.tsv")):
    mode, cpu = path.parent.name.split("-")
    assert mode in ("plain", "jit")
    groups = [("daily", 16)] if sys.argv[2:] == ["recheck"] else [("linear", 14), ("daily", 16)]
    assert [s.split()[2] for s in path.read_text().splitlines()] == ["0"] * len(groups)
    for group, n in groups:
        rows = (path.parent / (group + ".txt")).read_text().splitlines()[1:1+n]
        data = {}
        for row in rows:
            name, *xs = row.split()
            old, new, speed, lower, upper, cold_old, cold_new, total, cpu_ratio = map(float, xs)
            data[name] = (old, new, speed, cpu_ratio, cold_old / cold_new)
        assert len(data) == n
        for name, values in data.items():
            print(mode, cpu, group + "/" + name, *(round(x, 5) for x in values), sep="\t")
        sets = {group: list(data)}
        if group == "linear":
            sets["direct"] = ["identity", "suffix", "computed", "prefix", "deep", "detached", "after"]
        for name, selection in sets.items():
            columns = zip(*(data[case] for case in selection))
            print(mode, cpu, name, *(round(geometric_mean(col),5) for col in columns), sep="\t")
