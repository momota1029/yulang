"""Eight simultaneous updates on a ring, starting at bit pattern 13."""
from pathlib import Path
from statistics import median
from time import perf_counter_ns
import sys


def loop(n):
    a,b,c,d,e,f,g,h = True,False,True,True,False,False,False,False
    for _ in range(n):
        a,b,c,d,e,f,g,h = (
            h != (a or b), a != (b or c), b != (c or d), c != (d or e),
            d != (e or f), e != (f or g), f != (g or h), g != (h or a))
    return a+2*b+4*c+8*d+16*e+32*f+64*g+128*h


def packed(n):
    x = 13
    for _ in range(n):
        x = ((x<<1 | x>>7) ^ (x | x>>1 | x<<7)) & 255
    return x


def cycle(n):
    x = 13
    seen, history = {}, []
    for i in range(n):
        if x in seen:
            j = seen[x]
            return history[j + (n-i) % (i-j)]
        seen[x] = i
        history.append(x)
        x = ((x<<1 | x>>7) ^ (x | x>>1 | x<<7)) & 255
    return x


print("rows", "mode", "answer", "median_ns", *range(9), sep="\t")
for n in (4097,65536):
    expected = int((Path(sys.argv[1])/f"ring{n}.out").read_text())
    for run in (loop, packed, cycle):
        times = []
        for _ in range(41):
            start = perf_counter_ns()
            value = run(n)
            times.append(perf_counter_ns()-start)
            assert value == expected
        print(n, run.__name__, value, median(times[32:]), *times[32:], sep="\t")
