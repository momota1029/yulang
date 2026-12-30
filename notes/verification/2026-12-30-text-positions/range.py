"""Run in a fresh folder, or just report an existing set of process logs."""
import csv
from os import environ
from pathlib import Path
from statistics import median
import subprocess
import sys


def measure(d, gp, before, after):
    d.mkdir()
    env = dict(environ, YUAMI_CACHE="off", YULANG_CACHE="off")
    commands = {"pre": [str(before/"yuami"), "chars.yu"],
                "post": [str(after/"yuami"), "chars.yu"],
                "js": ["node", "g.js", "chars"],
                "py": ["python3", "-B", "g.py", "chars"]}
    for n in range(6):
        pair = ["pre", "post"] if n % 2 else ["post", "pre"]
        for name in [*pair, "js", "py"]:
            with (d/f"{name}-{n}.log").open("w") as f:
                subprocess.run(commands[name], cwd=gp, env=env, stdout=f, check=True, timeout=60)


def report(d):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["program", "process", "first_ns", "second_ns", "median_ms"])
    for tag in ("pre", "post", "js", "py"):
        for n in range(6):
            lines = (d/f"{tag}-{n}.log").read_text().splitlines()
            assert len(lines) >= 6 and all(int(x) == 2200 for x in lines[::2])
            times = list(map(int, lines[3:6:2]))
            out.writerow([tag, n, *times, median(times) / 1e6])


if __name__ == "__main__":
    if len(sys.argv) > 2:
        measure(*[Path(p).resolve() for p in sys.argv[1:]])
    report(Path(sys.argv[1]))
