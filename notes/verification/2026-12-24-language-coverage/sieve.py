def primes(n):
    flags = [True for _ in range(n + 1)]
    for i in range(2, n + 1):
        if i * i > n:
            break
        if flags[i]:
            for j in range(i, n // i + 1):
                flags[i * j] = False
    result = 0
    for k in range(2, n + 1):
        if flags[k]:
            result += 1
    return result


print(primes(1_000_000))
