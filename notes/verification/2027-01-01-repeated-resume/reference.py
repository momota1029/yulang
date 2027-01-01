"""The same integer recurrence with direct calls, without handlers or a VM."""
from statistics import median
from time import perf_counter_ns


def total(rows):
    s = 0
    for i in range(rows):
        a, b = i, 5
        for n in range(64, 0, -1):
            a, b = a+n, b+a
        s += b*2+1
    return s


print("rows", "answer", "median_ns", *range(9), sep="\t")
for rows in (64, 512, 4096):
    runs = []
    for _ in range(13):
        start = perf_counter_ns()
        value = total(rows)
        runs.append(perf_counter_ns()-start)
        assert value == rows*(174731 + 64*(rows-1))
    print(rows, value, median(runs[4:]), *runs[4:], sep="\t")
