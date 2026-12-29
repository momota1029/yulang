"""Compare two warmed compilers on the same exact source files (Linux x86-64)."""
import argparse
from contextlib import contextmanager, ExitStack
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
INPUTS = [
    ("paper", "examples/yumark_paths/main.yu", 1),
    ("paper", "examples/yumark_graphics/main.yu", 1),
    ("cli", "examples/stats/regression.yu", 1),
    ("cli", "notes/verification/register-throughput/numeric/gram.yu", 3),
    ("cli", "tools/continuations/cps/workloads/fib.yu", 50),
]


@contextmanager
def compiler(executable):
    with subprocess.Popen([executable.resolve()], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as child:
        try:
            yield child
        finally:
            child.stdin.close()
            child.wait(timeout=15)
        if child.returncode:
            raise RuntimeError(f"{executable} exited with {child.returncode}")


def run(child, mode, path, count):
    print(count, mode, path, file=child.stdin, flush=True)
    line = child.stdout.readline()
    if not line:
        raise RuntimeError(f"no reply for {path}")
    route, words, first, second = line.split()
    return (route, int(words)), int(first), int(second)


def compare(builds):
    expected = {}
    for name, keys in [("counts", ("requests", "bytes")), ("time", ("cpu_ns", "wall_ns"))]:
        with ExitStack() as stack:
            pair = [(tag, stack.enter_context(compiler(folder / name)))
                    for tag, folder in builds]
            for mode, path, repeat in INPUTS:
                count = 1 if name == "counts" else repeat
                for sample in range(2 if name == "counts" else 4):
                    order = reversed(pair) if sample % 2 else pair
                    for position, (tag, child) in enumerate(order):
                        result, first, second = run(child, mode, path, count)
                        if result != expected.setdefault(path, result):
                            raise ValueError(f"route or program length changed for {path}")
                        print(json.dumps(dict(path=path, sample=sample, position=position,
                                              build=tag, count=count, route=result[0],
                                              words=result[1], **{keys[0]: first, keys[1]: second})),
                              flush=True)


def recheck(builds):
    # Interleave short batches so one burst of contention cannot consume a
    # whole pair of the small input. Leave the full regression program intact.
    with ExitStack() as stack:
        pair = [(tag, stack.enter_context(compiler(folder / "time")))
                for tag, folder in builds]
        for path, repeat, batches in [(INPUTS[4][1], 100, 10), (INPUTS[2][1], 1, 1)]:
            for sample in range(6):
                for batch in range(batches):
                    order = reversed(pair) if (sample + batch) % 2 else pair
                    for position, (tag, child) in enumerate(order):
                        result, cpu, wall = run(child, "cli", path, repeat)
                        if result != ("registers", 0):
                            raise ValueError(f"changed dispatch for {path}")
                        print(json.dumps(dict(path=path, sample=sample, batch=batch,
                                              position=position, build=tag, count=repeat,
                                              cpu_ns=cpu, wall_ns=wall)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    operation = recheck if args.recheck else compare
    operation([("before", args.before), ("after", args.after)])
