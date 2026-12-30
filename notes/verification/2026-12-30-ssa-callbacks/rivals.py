"""Explicit state and iteration, including construction of the input lists."""
from pathlib import Path
import sys
import time


def size(name):
    return 1025 if name in ("rec", "right", "wrap") else 32771


def run(name, n):
    if name in ("wrap", "right"):
        xs = [i + 1 for i in range(n)]
        v = 7
        for x in reversed(xs):
            v = (x * 7 + v * 13) % 10007
        return v
    if name == "num":
        v = 1
        for i in range(1, n + 1):
            v = i - v
        return v
    if name == "dots":
        xs = [i * 1.0 - 0.25 for i in range(n)]
        v = 0.25
        for x in xs:
            v += x
        return v
    if name in ("reverse", "sum"):
        xs = [i * 7 + 1 for i in range(n)]
        v = 3
        if name == "sum":
            for x in xs:
                v += x
        else:
            for x in xs:
                v = (v * 31 + x) % 10007
        return v
    v = 3
    if name == "partial":
        for i in range(n):
            v += 3 * i
        return v
    s = 2
    if name == "multi":
        for i in range(n):
            a = 3 * i + s
            s += 1
            b = 2 * i + s
            s += 1
            v += a + b
    elif name == "branch":
        for i in range(n):
            if i < 32:
                v += i
            else:
                v += 3 * i + s
                s += 1
    elif name == "cut":
        for i in range(n):
            if 3 * i > (190 if n == 131 else 75000):
                return 3 * i + s
            v += 3 * i + s
            s += 1
    else:
        assert name in ("loop", "direct", "rec", "reducer", "callback")
        for i in range(n):
            v += 3 * i + s
            s += 1
    return v + s


def inputs(root):
    paths = sorted(Path(__file__).with_name("cases").glob("*.yu"))
    assert len(paths) == 15
    for folder in ("targets", "extra/compare"):
        dest = root / folder
        dest.mkdir(parents=True, exist_ok=True)
        for path in paths:
            name = path.stem
            n = size(name) if folder == "targets" else 131
            src = path.read_text().replace("131", str(n))
            if name == "cut" and n > 131:
                src = src.replace("190", "75000")
            (dest / path.name).write_text(src)
            (dest / (name + ".out")).write_text(str(run(name, n)) + "\n")


if __name__ == "__main__":
    case, arg = sys.argv[1:]
    if case == "inputs":
        inputs(Path(arg))
    else:
        count = size(case)
        for trial in range(int(arg)):
            start = time.perf_counter_ns()
            answer = run(case, count)
            print(trial, time.perf_counter_ns() - start, answer)
