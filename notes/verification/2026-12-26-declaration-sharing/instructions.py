"""Check which timed regions were counted and report their guest instructions."""
from pathlib import Path
import sys

run = sys.argv[1]
clocks = [tuple(map(int, line.split())) for line in Path(run + ".clocks").read_text().splitlines()]
assert len(clocks) == 122
samples = [line.split() for line in Path(run + ".matched").read_text().splitlines()]
assert len(samples) == 24
measured = [s for s in samples if s[1] != "0"]
starts = [1 + base + k for base in (0, 40, 80) for k in (10, 14, 20, 26, 30, 34)]
for part, (i, fields) in enumerate(zip(starts, measured, strict=True), 1):
    thread, wall, cpu = clocks[i]
    other, end, used = clocks[i + 1]
    assert thread == other
    assert (end - wall, used - cpu) == (int(fields[5]), int(fields[8]))
    lines = Path(f"{run}.cg.{part}").read_text().splitlines()
    assert "events: Ir" in lines and f"part: {part}" in lines
    summary, = [int(line.split()[1]) for line in lines if line.startswith("summary:")]
    print(*fields[:4], summary)
assert not Path(f"{run}.cg.{len(starts) + 1}").exists()
