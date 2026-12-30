"""Iterative reference. Each call includes building all input arrays."""
from pathlib import Path
import sys
import time


def run(name, n):
    if name in ("arr", "dependent", "through", "loop_list", "hoisted", "via_partial"):
        xs = [7, 33, 11, 26, 5, 18, 1, 8] if name == "arr" else [i * 17 + 3 for i in range(64)]
        size = len(xs)
        ys = range(n) if name in ("arr", "dependent") else [i * 3 for i in range(n)]
        s = 3
        if name in ("hoisted", "via_partial"):
            k = 51

            def f(x):
                return x + 1 if x < k else x - k

            for i in ys:
                s = f(xs[(s + i) % size])
        else:
            for i in ys:
                s = xs[(s + i) % size]
        return s
    if name == "length":
        xs = [i * 3 for i in range(n)]
        i, s = 0, 17
        while i < len(xs):
            s += xs[i]
            i += 1
        return s
    if name == "pair_tail":
        xs = [i * 17 + 3 for i in range(64)]
        a, b = 0, 7
        while n:
            a, b = b, a + xs[(b + n) % 64]
            n -= 1
        return b
    s = 0
    if name == "tally":
        k = 41

        def f(i):
            return i * 7 if i < k else i - k

        for i in range(n):
            s += f(i)
        return s
    if name == "real":
        xs = [i + 0.25 for i in range(64)]

        def times(x):
            return x * 2.0

        for i in range(n):
            s += times(xs[i * 7 % 64])
        return s
    if name == "bits":
        xs = [i < 23 for i in range(64)]
        for i in range(n):
            s += 1 if xs[(s + i) % 64] else 2
        return s
    xs = [i * 3 for i in range(64)]
    if name == "back":
        while n:
            s += xs[n * 7 % 64]
            n -= 1
    elif name == "outer":
        def h(a, b):
            return a * 3 + b

        for i in range(n):
            s += h(i, xs[i % 64])
    elif name == "nestdep":
        for i in range(n):
            t = 0
            for j in range(10):
                t += xs[(i * j + t) % 64]
            s += t
    elif name == "send":
        state = 1
        for i in range(n):
            v = xs[i % 64] * 5
            if v < 500:
                s += state + 1
                state += v
            else:
                s += state - 3
                state -= v
        return s + state
    else:
        raise ValueError(name)
    return s


if __name__ == "__main__":
    if sys.argv[1] == "inputs":
        here = Path(__file__).resolve().parent
        for sub, n in [("small", 131), ("cases", 32771)]:
            dest = Path(sys.argv[2]) / sub
            dest.mkdir(parents=True, exist_ok=True)
            for p in sorted((here / "cases").glob("*.yu")):
                (dest / p.name).write_text(p.read_text().replace("32771", str(n)))
                (dest / (p.stem + ".out")).write_text(f"{run(p.stem, n)}\n")
    else:
        for trial in range(int(sys.argv[2])):
            start = time.perf_counter_ns()
            answer = run(sys.argv[1], 32771)
            print(trial, time.perf_counter_ns() - start, answer)
