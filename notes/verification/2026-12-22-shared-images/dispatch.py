"""Compare checked execution choices and the results against the reference VM."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-22-inference-costs"))
from cases import coverage


def choices(build, inputs):
    process = subprocess.run([build / "cps_compare", "--coverage", *inputs], capture_output=True,
                             timeout=1800, text=True)
    if process.returncode or process.stderr:
        raise RuntimeError((build, process.returncode, process.stderr[:2000]))
    lines = process.stdout.splitlines()
    print(build.name, lines[-1], flush=True)
    if len(lines) != len(inputs) + 1 or not lines[-1].endswith("mismatches=0"):
        raise RuntimeError("Incomplete comparison")
    modes = []
    for path, line in zip(inputs, lines):
        mode, observed = line.split("\t", 1)
        if str(path) != observed:
            raise ValueError((path, line))
        modes.append(mode)
    return modes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    paths = list(coverage(args.root.resolve()))
    with ThreadPoolExecutor(max_workers=2) as pool:
        old, new = pool.map(lambda b: choices(b, paths), [args.before, args.after])
    changes = [(a, b, p) for a, b, p in zip(old, new, paths) if a != b]
    for change in changes:
        print(*change)
    if len(changes) != 1 or changes[0][:2] != ("script", "registers"):
        raise ValueError("Unexpected change in dispatch")
    text = changes[0][2].read_text()
    if not all(s in text for s in ("my last =", "nested_f_test", "say: last.sum_sq")):
        raise ValueError("Expected the nested F-test with a local binding named last")
