"""Compare complete Yulang compilations in alternating pairs of processes."""
import argparse
from pathlib import Path
from statistics import median
import subprocess
import time

from compile_probe import compile_probe


def inputs():
    examples = Path("examples")
    return [examples / "showcase.yu", *sorted(examples.glob("[01]*.yu")),
            *sorted((examples / "playground").glob("*.yu"))]


def report(lines, files):
    rows = {}
    for line in lines:
        key, size, ns, words = line.split()
        if key in rows:
            raise ValueError(f"duplicate row {key}")
        rows[key] = int(size), int(ns), int(words)
    scripts = list(map(str, files))
    docs = [f"document{i}" for i in range(4)]
    if list(rows) != ["prelude", *scripts, "bindings", *docs]:
        raise ValueError("unexpected compilation sequence")
    counts = {k: (size, words) for k, (size, _, words) in rows.items()}
    times = {k: rows[k][1] for k in ("prelude", "bindings", "document0")}
    times["scripts"] = sum(rows[k][1] for k in scripts)
    times["edits"] = median(rows[k][1] for k in docs[1:])
    return counts, times


def summarize(log, files, rounds):
    lines = log.splitlines()
    # One prelude per process. Every round creates a new manuscript session.
    width = len(files) + 5
    if len(lines) != 1 + rounds * width:
        raise ValueError("incomplete compilation log")
    counts, first = report(lines[:1 + width], files)
    repeats = []
    for start in range(1 + width, len(lines), width):
        current, times = report([lines[0], *lines[start:start + width]], files)
        if counts != current:
            raise ValueError("input sizes or instruction counts changed between rounds")
        repeats.append(times)
    if repeats:
        for key in ("scripts", "bindings", "document0", "edits"):
            first[f"repeat.{key}"] = median(t[key] for t in repeats)
    return counts, first


def compare(baseline, current, pairs, rounds):
    files = inputs()
    expected = None
    groups = {"baseline": [], "current": []}
    programs = {"baseline": baseline, "current": current}
    start = time.monotonic()
    for pair in range(pairs):
        for name in (reversed(programs) if pair % 2 else programs):
            log = subprocess.check_output(
                [programs[name], str(rounds), "notes/verification/yumark-math-script.yu", *files],
                timeout=60, text=True)
            counts, times = summarize(log, files, rounds)
            if expected is not None and counts != expected:
                raise ValueError(f"input sizes or instruction counts differ for {name}")
            expected = counts
            groups[name].append(times)
    size = sum(expected[str(f)][0] for f in files)
    print(f"{len(files)} scripts ({size} bytes), {expected['bindings'][0]} binding bytes, "
          f"{expected['document0'][0]} document bytes, "
          f"{2 * pairs} runs × {rounds} rounds in {time.monotonic()-start:.2f}s")
    for key in groups["baseline"][0]:
        for name, samples in groups.items():
            values = [t[key] / 1e6 for t in samples]
            print(f"{key:16} {name:8} median {median(values):8.3f} ms",
                  *(f"{v:.3f}" for v in values))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=1, help="input sets per process")
    parser.add_argument("--link", action="store_true", help="link TARGET_DIR into OUTPUT")
    parser.add_argument("--native", action="store_true", help="link with the native CLI allocator")
    parser.add_argument("first", type=Path, help="baseline binary or Cargo target directory")
    parser.add_argument("second", type=Path, help="current binary or output binary")
    options = parser.parse_args()
    if options.native and not options.link:
        parser.error("--native requires --link")
    if options.link:
        crates = ["yu_core", "mimalloc"] if options.native else ["yu_core"]
        cfg = ["native_allocator"] if options.native else []
        compile_probe(options.first, "compile_scripts.rs", options.second, crates, cfg=cfg)
    else:
        if min(options.pairs, options.rounds) < 1:
            parser.error("pairs and rounds must be positive")
        compare(options.first.resolve(), options.second.resolve(), options.pairs, options.rounds)
