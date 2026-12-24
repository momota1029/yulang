def count(v):
    x = v
    steps = 0
    while x != 1:
        x = x // 2 if x % 2 == 0 else 3 * x + 1
        steps += 1
    return steps


def total(n):
    result = 0
    for i in range(1, n + 1):
        result += count(i)
    return result


print(total(100_000))
