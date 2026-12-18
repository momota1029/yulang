"""Alternate whole rounds of the uninstrumented compiler on Linux."""
from contextlib import ExitStack
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

from compile_scripts import inputs, report
from measure_phases import inputs as documents


def compare(programs):
    base = inputs()
    expected = None
    with tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
        work = Path(temp)
        text = work / "text.yu"
        text.write_text(documents()["text"])
        gate = work / "gate.yu"
        # Each process opens its own gate. File reads precede the timers.
        processes = []
        for i, program in enumerate(programs):
            trigger = work / f"gate{i}.yu"
            os.mkfifo(trigger)
            child = stack.enter_context(subprocess.Popen(
                [program, "6", "notes/verification/yumark-math-script.yu", trigger, *base, text],
                stdout=subprocess.PIPE, text=True,
            ))
            stack.callback(child.terminate)
            processes.append((trigger, child, child.stdout.readline()))
        for trial in range(6):
            for i in (trial % 2, 1 - trial % 2):
                trigger, child, prelude = processes[i]
                trigger.write_text("()\n")
                lines = [prelude, *(child.stdout.readline() for _ in range(len(base) + 7))]
                # The gate path is immaterial. Compare the same bytes and
                # number of control words in both versions at every step.
                lines[1] = lines[1].replace(str(trigger), str(gate))
                counts, times = report(lines, [gate, *base, text])
                if expected is not None and counts != expected:
                    raise ValueError("input sizes or instruction counts differ")
                expected = counts
                if trial:
                    scripts = [int(line.split()[2]) for line in lines[2:2 + len(base)]]
                    values = (sum(scripts), int(lines[2 + len(base)].split()[2]),
                              times["bindings"], times["document0"], times["edits"])
                    yield trial, i, values
        for _, child, _ in processes:
            if child.wait(timeout=10) != 0:
                raise ValueError("compilation failed")


if __name__ == "__main__":
    rows = [[], []]
    for trial, i, values in compare(sys.argv[1:]):
        print(trial, i, *values, flush=True)
        rows[i].append(values)
    for key, a, b in zip(("scripts", "text", "bindings", "paper", "edits"),
                         *[zip(*group) for group in rows]):
        print(key, *(f"{median(s)/1e6:.3f} ({min(s)/1e6:.3f}–{max(s)/1e6:.3f})" for s in (a, b)),
              f"{median(b)/median(a)-1:+.1%}")
