"""Eight Boolean states. Read the sequential oracle outside the timer."""
from pathlib import Path
from statistics import median
from time import perf_counter_ns
import sys


def loop(n):
    a,b,c,d,e,f,g,h = False,False,False,False,False,False,False,True
    for _ in range(n):
        a,b,c,d,e,f,g,h = h or f,a,b or h,c,d,e,f,g
    return sum(v << i for i,v in enumerate((a,b,c,d,e,f,g,h)))


def block(n):
    x = 128
    rows = [160,1,130,4,8,16,32,64]
    while n:
        if n & 1:
            x = sum(1 << i for i,mask in enumerate(rows) if x & mask)
        n >>= 1
        if n:
            square = []
            for mask in rows:
                paths = 0
                while mask:
                    paths |= rows[(mask & -mask).bit_length()-1]
                    mask &= mask-1
                square.append(paths)
            rows = square
    return x


print("rows", "mode", "answer", "median_ns", *range(9), sep="\t")
for n in (4097,65536):
    expected = int((Path(sys.argv[1])/f"cycle8_{n}.out").read_text())
    for run in (loop, block):
        times = []
        for _ in range(41):
            start = perf_counter_ns()
            value = run(n)
            times.append(perf_counter_ns()-start)
            assert value == expected
        print(n, run.__name__, value, median(times[32:]), *times[32:], sep="\t")
