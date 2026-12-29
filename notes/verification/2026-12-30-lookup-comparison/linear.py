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
    keys = [0]*64
    results = [0]*64
    for k in range(p, p+4096):
        x = xs[k]
        i = x & 63
        if keys[i] != x:
            keys[i] = x
            results[i] = value(x)
        total += results[i]
    elapsed = perf_counter_ns() - a
    print(total, elapsed)
