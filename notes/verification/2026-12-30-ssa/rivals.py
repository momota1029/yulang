"""Direct state updates for the two handlers and the tuple loop."""
import sys
from time import perf_counter_ns


def mixed(n):
    acc = state = 0
    for i in range(n):
        for v in [i + 1, i + 3]:
            if v < 1500:
                acc += state + 1
                state += v
            else:
                acc += state - 3
                state -= v
    return acc + state


def computed(n):
    s = 0
    for i in range(n):
        for x, y in [(i + 2, i * 3), (i * 2, n - i), (n, i + 1)]:
            s += x + y if x < y else x - y
    return s


def branch(n):
    s = 0
    for i in range(n):
        v = 2 * i + 1
        if v < 1500:
            s += v
        else:
            s -= v
    return s


if __name__ == "__main__":
    run = {"mixed": mixed, "computed": computed, "branch": branch}[sys.argv[1]]
    rows = []
    for _ in range(2 + 4):
        start = perf_counter_ns()
        answer = run(65536)
        elapsed = perf_counter_ns() - start
        rows.append(f"{elapsed} {answer}")
    print("\n".join(rows))
