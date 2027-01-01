"""Ratios by input and geometric means by group, separately for each CPU/build."""
from pathlib import Path
from statistics import geometric_mean
import sys

where = Path(sys.argv[1])
print("mode", "cpu", "case", "old_ms", "new_ms", "speedup", "cpu_ratio", "first_ratio", sep="\t")
for path in sorted(where.glob("*-*/meter.tsv")):
    mode, cpu = path.parent.name.split("-")
    assert mode in ("plain", "jit")
    groups = [("linear", 52), ("daily", 16)]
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
            sets["new"] = [case for case in data if case.startswith("b_")]
            sets["ordinary"] = [case for case in data if case.startswith("b_plain")]
            sets["effect"] = [case for case in data if case.startswith("b_eff")]
            sets["mutual"] = [case for case in data if case.startswith("b_eff_mutual")]
            sets["existing"] = [case for case in data if not case.startswith("b_")]
            sets["routes"] = [case for case in data if case.startswith("r_")]
            sets["batch"] = ["r_count8", "r_count48", "r_sum", "r_recursive_mixed"]
            assert [len(sets[k]) for k in ("new", "ordinary", "effect", "existing", "routes")] == [12, 5, 7, 40, 13]
            assert sets["mutual"]
        for name, selection in sets.items():
            columns = zip(*(data[case] for case in selection))
            print(mode, cpu, name, *(round(geometric_mean(col),5) for col in columns), sep="\t")
