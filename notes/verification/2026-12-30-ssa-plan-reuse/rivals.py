"""Equivalent computations with ordinary early return and local variables."""
import sys
import time


def stop(j):
    s, offset = 7*j, j % 32
    for i in range(64):
        v = i + offset
        if v >= 31:
            return s + v
        s += v
    return s


def reply(j):
    s, a = 7*j, j
    for i in range(64):
        v = i + j
        if v < 500:
            a += s + 1
            s += v
        else:
            a += s - 3
            s -= v
    return a + s


def product(j):
    s = j
    for i in range(64):
        for x, y in [(i+2, i*3), (i*2, 64-i), (64, i+1)]:
            s += x+y if x < y else x-y
    return s


def many(f):
    total = 0
    for j in range(1024):
        total += f(j)
    return total


if __name__ == "__main__":
    f = {"stop": stop, "reply": reply, "product": product}[sys.argv[1]]
    for _ in range(int(sys.argv[2])):
        start = time.perf_counter_ns()
        answer = many(f)
        print(time.perf_counter_ns() - start, answer)
