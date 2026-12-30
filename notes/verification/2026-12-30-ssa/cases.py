"""Standalone loops and handlers with integer checksums computed in Python."""
from pathlib import Path
import sys


def generate(root, n):
    def emit(name, source, answer):
        path = root / f"{name}_{n}"
        path.with_suffix(".yu").write_text(source.strip() + "\n")
        path.with_suffix(".out").write_text(f"{answer}\n")

    variable = computed = repeated = branch = remainder = 0
    replies = sent = 0
    acc = state = 0
    for i in range(n):
        for x, y in ((1, 2), (3, 4), (5, 6), (7, 8)):
            if x < 6 and i > y:
                variable += x * i + y
        for x, y in ((i + 2, i * 3), (i * 2, n - i), (n, i + 1)):
            computed += x + y if x < y else x - y
        if i < 3000:
            repeated += 3 * i
        repeated += i + 2
        value = 2 * i + 1
        branch += value if value < 1500 else -value
        if i % 5 < 2:
            remainder = (31 * remainder + value) % 1000003
        replies += sent + 1
        sent += i + 1
        for value in (i + 1, i + 3):
            if value < 1500:
                acc += state + 1
                state += value
            else:
                acc += state - 3
                state -= value

    emit("variable", f"""
my run n =
    my a = n-{n - 1}
    my $s = 0
    for i in 0..<n:
        for (x,y) in [(a,2),(3,4),(5,6),(7,8)]:
            if x < 6 and i > y: &s += x*i+y
    $s
say: run {n}
""", variable)

    emit("computed", f"""
my run n =
    my $s = 0
    for i in 0..<n:
        for (x,y) in [(i+2,i*3),(i*2,n-i),(n,i+1)]:
            if x < y: &s += x+y
            else: &s += x-y
    $s
say: run {n}
""", computed)

    emit("emit", f"""
act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        if i < 3000: out::give (i*3)
        out::give (i+2)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (), s+v)
    _ -> s
say: total(numbers {n}, 0)
""", repeated)

    emit("branch", f"""
act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        out::give (2*i+1)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 1500: total(k (), s+v) else: total(k (), s-v)
    _ -> s
say: total(numbers {n}, 0)
""", branch)

    emit("reply", f"""
act out:
    our give: int -> int
my numbers n =
    my $a = 0
    for i in 0..<n:
        my delta = out::give (i+1)
        &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (s+1), s+v)
    ans -> ans+s
say: total(numbers {n}, 0)
""", replies + sent)

    emit("mixed", f"""
act out:
    our give: int -> int
my numbers n =
    my $a = 0
    for i in 0..<n:
        for v in [i+1,i+3]:
            my delta = out::give v
            &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 1500: total(k (s+1), s+v) else: total(k (s-3), s-v)
    ans -> ans+s
say: total(numbers {n}, 0)
""", acc + state)

    emit("mod", f"""
act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        if std::int::mod i 5 < 2: out::give (2*i+1)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (), std::int::mod (s*31+v) 1000003)
    _ -> s
say: total(numbers {n}, 0)
""", remainder)


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    directory.mkdir()
    for size in (32, 2048, 65536):
        generate(directory, size)
