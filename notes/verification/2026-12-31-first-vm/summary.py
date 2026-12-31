"""Compare all cohorts and preserve individual ratios and order."""
from pathlib import Path
from statistics import geometric_mean
import sys


def read(path, size):
    result = {}
    for row in path.read_text().splitlines()[1:]:
        fields = row.split()
        if len(fields) >= 6:
            assert fields[0] not in result
            result[fields[0]] = float(fields[3])
    assert len(result) == size, path
    return {"geomean": geometric_mean(result.values()), **result}


sizes = {"first-balanced": 12, "cold-balanced": 26, "main": 14, "paths": 12,
         "warm": 26, "daily": 16, "first": 12, "cold": 26}
print("mode", "suite", "case", "forward", "reverse", sep="\t")
for mode in ("jit", "plain"):
    root = Path(sys.argv[1]) / mode
    for suite, size in sizes.items():
        name = suite + ".txt"
        forward = read(root / "forward" / name, size)
        reverse = {} if suite == "main" or "--forward" in sys.argv else read(root / "reverse" / name, size)
        assert not reverse or forward.keys() == reverse.keys()
        for case, value in forward.items():
            other = f"{reverse[case]:.4f}" if reverse else "-"
            print(mode, suite, case, f"{value:.4f}", other, sep="\t")
