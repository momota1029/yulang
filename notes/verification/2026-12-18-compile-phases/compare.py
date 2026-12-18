"""Alternate whole rounds of the uninstrumented compiler on Linux."""
import argparse
from contextlib import ExitStack
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

from compile_scripts import inputs, report
from measure_phases import inputs as documents


def compare(programs, typed=False, pairs=5):
    base = inputs()
    expected = None
    with tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
        work = Path(temp)
        text = work / "text.yu"
        docs = documents()
        text.write_text(docs["text"])
        files = [*base, text]
        if typed:
            annotated = work / "typed.yu"
            annotated.write_text(docs["bindings"].replace("scale x y =", "scale (x:int) (y:int):int ="))
            files.append(annotated)
        gate = work / "gate.yu"
        # Each process opens its own gate. File reads precede the timers.
        processes = []
        for i, program in enumerate(programs):
            trigger = work / f"gate{i}.yu"
            os.mkfifo(trigger)
            child = stack.enter_context(subprocess.Popen(
                [program, str(pairs + 1), "notes/verification/yumark-math-script.yu", trigger, *files],
                stdout=subprocess.PIPE, text=True,
            ))
            stack.callback(child.terminate)
            processes.append((trigger, child, child.stdout.readline()))
        for trial in range(pairs + 1):
            for i in (trial % 2, 1 - trial % 2):
                trigger, child, prelude = processes[i]
                trigger.write_text("()\n")
                lines = [prelude, *(child.stdout.readline() for _ in range(len(files) + 6))]
                # The gate path is immaterial. Compare the same bytes and
                # number of control words in both versions at every step.
                lines[1] = lines[1].replace(str(trigger), str(gate))
                counts, times = report(lines, [gate, *files])
                if expected is not None and counts != expected:
                    raise ValueError("input sizes or instruction counts differ")
                expected = counts
                if trial:
                    ns = [int(line.split()[2]) for line in lines[2:2 + len(files)]]
                    values = (sum(ns[:len(base)]), ns[len(base)], times["bindings"],
                              *ns[len(base) + 1:], times["document0"], times["edits"])
                    yield trial, i, values
        for _, child, _ in processes:
            if child.wait(timeout=10) != 0:
                raise ValueError("compilation failed")


if __name__ == "__main__":
    rows = [[], []]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--typed", action="store_true")
    parser.add_argument("--pairs", type=int, default=5)
    parser.add_argument("programs", nargs=2)
    options = parser.parse_args()
    if options.pairs < 1:
        parser.error("--pairs must be positive")
    keys = ["scripts", "text", "bindings"]
    if options.typed:
        keys.append("typed")
    for trial, i, values in compare(options.programs, options.typed, options.pairs):
        print(trial, i, *values, flush=True)
        rows[i].append(values)
    for key, a, b in zip([*keys, "paper", "edits"], *[zip(*group) for group in rows], strict=True):
        print(key, *(f"{median(s)/1e6:.3f} ({min(s)/1e6:.3f}–{max(s)/1e6:.3f})" for s in (a, b)),
              f"{median(b)/median(a)-1:+.1%}")
