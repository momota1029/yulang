from time import perf_counter_ns


def run(count):
    total = 0
    for i in range(256):
        a, b = i, 5
        for n in range(count, 0, -1):
            a, b = a + n, b + a
        total += b
    return total


for count in (64, 4096):
    for k in range(-16, 31):
        start = perf_counter_ns()
        value = run(count)
        elapsed = perf_counter_ns() - start
        print(count, k, elapsed, value)
