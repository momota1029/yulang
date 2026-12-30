"""Equivalent integer computation with direct state and ordinary early returns."""
import sys
import time


def first(n):
    s = 7
    for i in range(n):
        v = i + 1
        if v < 32769:
            s += v
        else:
            return 3 * s + v
    return s


def reply(n):
    s, acc = 3, 11
    for i in range(10, n + 10):
        for v in [i * 2 - 20, i * 2 - 19]:
            if v == 65535:
                return s * 2 + v + 100
            if v < 120:
                delta = s + 1
                s += v
            else:
                delta = v
                s -= 1
            acc += delta
    return acc + s + 100


def skip(n):
    s = 0
    for i in range(n):
        if i % 3 == 1:
            continue
        v = i + 1
        if v < 57:
            s += v
        elif v > 49152:
            return s - v
        else:
            s += 2 * v
    return s


run = {"first": first, "reply": reply, "skip": skip}[sys.argv[1]]
for _ in range(72):
    start = time.perf_counter_ns()
    answer = run(65536)
    elapsed = time.perf_counter_ns() - start
    print(elapsed, answer)
