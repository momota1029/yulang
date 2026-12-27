"""Compare Linux/glibc allocation counters for the three public API intervals."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
for case, folder in (("open", root), ("consume", root / "consume")):
    for version in ("before", "after"):
        def rows(suffix):
            path = folder / f"alloc-{version}.{suffix}"
            return [list(map(int, line.split())) for line in path.read_text().splitlines()]

        clocks, counts, runs = rows("clocks"), rows("counts"), rows("log")
        assert len(clocks) == len(counts) == 24 and len(runs) == 4
        assert len({tid for tid, _, _ in clocks}) == 1
        assert all(len(row) == 5 for row in counts)
        for trial, (number, *times) in enumerate(runs):
            assert trial == number and len(times) == 3
            for index, label in enumerate(("initial", "middle", "first")):
                start = trial * 6 + index * 2
                assert times[index] == clocks[start + 1][1] - clocks[start][1]
                if trial:
                    delta = [b - a for a, b in zip(counts[start], counts[start + 1])]
                    assert min(delta) >= 0
                    print(case, version, trial, label, *delta)
