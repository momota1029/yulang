"""Medians of session medians. Range of speed ratios across matched sessions."""
from pathlib import Path
from statistics import median, geometric_mean
import csv
import sys

root = Path(sys.argv[1])
control = set(p.stem for p in Path(sys.argv[2]).glob("inputs/control/*.yu"))
assert len(control) == 16
print("build cpu case old_us new_us ratio low high cpu_ratio".replace(" ", "\t"))
for mode in ("plain", "jit"):
    for cpu in sys.argv[3:]:
        with (root / f"{mode}-{cpu}.csv").open() as f:
            rows = list(csv.DictReader(f))
        assert len(rows) == 205
        daily = []
        for name in sorted({r["case"] for r in rows}):
            def times(engine, key="median_ns"):
                return [int(r[key])/1e3 for r in rows if r["case"] == name and r["engine"] == engine]
            old, new = times("old"), times("new")
            if not old:
                assert name == "fib1000000" and len(new) == 1
                print(mode, cpu, name, "-", f"{new[0]:.3f}", "-", "-", "-", "-", sep="\t")
                continue
            assert len(old) == len(new) == 3
            ratios = [a/b for a,b in zip(old, new)]
            speed = median(old)/median(new)
            if name in control:
                daily.append(speed)
            cpu_speed = median(times("old", "median_cpu_ns"))/median(times("new", "median_cpu_ns"))
            values = [median(old), median(new), speed, min(ratios), max(ratios), cpu_speed]
            print(mode, cpu, name, *(f"{x:.3f}" for x in values), sep="\t")
        assert len(daily) == len(control)
        print(mode, cpu, "daily_geomean", "-", "-", f"{geometric_mean(daily):.3f}", "-", "-", "-", sep="\t")
