"""Iterative versions, including the handler's reply and state update."""
from time import perf_counter_ns
import math


def euclid(a, b):
    while b:
        a, b = b, a % b
    return a


def pairs(f=euclid):
    total = 0
    for i in range(1, 121):
        for j in range(1, 121):
            total += f(i, j)
    return total


def vowels():
    b = ("the quick brown fox jumps over the lazy dog " * 200).encode()
    c = 0
    for i in range(len(b)):
        x = b[i]
        if x == 97 or x == 101 or x == 105 or x == 111 or x == 117:
            c += 1
    return c


def give():
    s, state = 0, 2
    for i in range(4096):
        x, n = i, i % 5
        while n:
            x += n + state
            state += 1
            n -= 1
        s += x
    return s + state


for name, f in [('gcd', pairs), ('gcd_builtin', lambda: pairs(math.gcd)),
                ('bytes', vowels), ('give', give)]:
    for i in range(112):
        start = perf_counter_ns()
        value = f()
        elapsed = perf_counter_ns() - start
        print(name, i, elapsed, value)
