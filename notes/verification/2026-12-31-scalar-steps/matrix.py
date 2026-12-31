"""Cross-check callback variants at the script and both register entries."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

columns = [
    (64, "i+1,2*i-13"),
    (131, "std::int::mod (41*i) 103,5-7*i"),
    (257, "std::int::div (113-3*i) (-7),std::int::mod (i-75) 19"),
]
cases = [
    "if x < y: s-y+x else: s+x*y",
    "if y > d: s-3*x else: s+y*y",
    "if x == d: s else: s+x-y",
    "if x < s: s-y else: s+x",
    "if x < y: s+x*x else: s-y*y",
    "if x < d: s+x*y else: s-y*x",
    "std::int::div (s-x*y) d",
    "std::int::mod (s+x*x-y) d",
    "std::int::div s d",
    "std::int::div (s+y) (x+999)",
    "s+d*x+y",
    "s+x*y-y",
]
with TemporaryDirectory() as tmp:
    sources = []
    for n, fields in columns:
        for i, expr in enumerate(cases):
            path = Path(tmp) / f"rows{n}_{i:02d}.yu"
            path.write_text(
                f"my xs = (0..<{n}).map: \\i -> ({fields})\n"
                f"my run seed d = xs.fold seed: \\s (x,y) -> {expr}\n"
                "say: (run (-37) 1, run 201 (-7), run 15 3)\n"
            )
            sources.append(path)
    result = run([sys.argv[1], *sources], text=True, capture_output=True)
    if result.returncode:
        sys.exit(result.stderr)
    rows = [s.split("\t") for s in result.stdout.splitlines()[1:]]
    assert len(rows) == len(sources)
    for path, row in zip(sources, rows):
        assert row[0] == path.stem and row[1] != "-", row
        print(row[0], row[-1], sep="\t")
