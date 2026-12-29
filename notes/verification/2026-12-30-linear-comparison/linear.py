from time import perf_counter_ns


def value(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


xs = [3 + (i*i*313 + 17*i) % 53 for i in range(4111)]
for p in range(15):
    a = perf_counter_ns()
    total = 0
    for k in range(p, p+4096):
        total += value(xs[k])
    elapsed = perf_counter_ns() - a
    print(total, elapsed)
