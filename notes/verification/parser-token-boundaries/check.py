"""Check literal token boundaries and measure long runs through the normal CLI.

Pass release CLIs for the old semantics and the corrected semantics, in that
order. Timings include source parsing and inference; only compare trials
with identical output. No external packages are required.
"""
from pathlib import Path
import statistics
import subprocess
import sys
import time


def run(cli, source, expected):
    start = time.perf_counter_ns()
    result = subprocess.run(
        [str(cli), "run", "--print-roots", "-"],
        input=source.encode(),
        capture_output=True,
        check=True,
        timeout=15,
    )
    elapsed = (time.perf_counter_ns() - start) / 1e6
    if result.stdout.strip() != f"run roots {expected}".encode():
        raise RuntimeError((str(cli), result.stdout, result.stderr))
    return elapsed


def compare(clis, source, expected):
    for cli in clis:
        run(cli, source, expected)
    values = [[], []]
    for trial in range(3):
        for side in (trial % 2, 1 - trial % 2):
            values[side].append(run(clis[side], source, expected))
    return " → ".join(
        f"{statistics.median(v):.3f} [{min(v):.3f}, {max(v):.3f}] ms"
        for v in values
    )


def main():
    before, after = (Path(s).resolve(strict=True) for s in sys.argv[1:])
    contrast = """case "か\u3099": rule { "か" | "か\u3099" } -> 1, _ -> 0
case "e\u0301": rule { word "\u0301" } -> 1, _ -> 0
case "ab": rule { "a" | "ab" } -> 1, _ -> 0
"""
    run(before, contrast, "[0, 1, 0]")
    run(after, contrast, "[1, 0, 0]")
    print("Grapheme rejection precedes alternative commitment; ASCII commitment unchanged.")
    # A long regional-indicator run distinguishes an advancing index from
    # repeatedly recomputing the contextual grapheme boundary at each token.
    cluster = "🇦🇧"
    count = 8192
    source = f'case "{cluster * count}!": rule {{ "{cluster}"+ "!" }} -> 1, _ -> 0'
    print(f"regional indicators, {count} clusters: {compare((before, after), source, '[1]')}")


if __name__ == "__main__":
    main()
