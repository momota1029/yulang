"""The reference executes each request directly, without a continuation."""
from pathlib import Path
import sys


def generate(dest, suite):
    dest.mkdir()
    def emit(name, source, result, steps, requests, stops):
        path = dest / name
        path.with_suffix(".yu").write_text(source.strip() + "\n")
        path.with_suffix(".out").write_text(f"{result}\n")
        path.with_suffix(".counts").write_text(f"{steps} {requests} {stops}\n")

    def first(n, limit, reverse=False):
        steps = min(n, limit + 1)
        answer = 7 + sum(range(1, min(n, limit) + 1))
        if limit < n:
            answer = 3 * answer + limit + 1
        stop = "3*s+v"
        resume = "total(k (), s+v)"
        if reverse:
            test = f"if v > {limit}: {stop} else: {resume}"
        else:
            test = f"if v < {limit+1}: {resume} else: {stop}"
        emit(f"first_{n}_{limit}_{int(reverse)}", f"""
act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        out::give (i+1)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> {test}
    _ -> s
say: total(numbers {n}, 7)
""", answer, steps, steps, int(limit < n))

    def replies(n, limit):
        acc, s = 11, 3
        for v in range(2*n):
            if v == limit:
                result = s*2 + v
                break
            if v < 120:
                acc += s + 1
                s += v
            else:
                acc += v
                s -= 1
        else:
            result = acc + s
        emit(f"reply_{n}_{limit}", f"""
act out:
    our give: int -> int
my numbers n =
    my $a = 11
    for i in 10..<(n+10):
        for v in [i*2-20,i*2-19]:
            my delta = out::give v
            &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v == {limit}: s*2+v else: if v < 120: total(k (s+1), s+v) else: total(k v, s-1)
    ans -> ans+s
say: total(numbers {n}, 3)+100
""", result + 100, min(n, limit//2+1), min(2*n, limit+1), int(limit < 2*n))

    def mixed(n, limit):
        s, count = 0, 0
        for i in range(n):
            if i % 3 == 1:
                continue
            count += 1
            v = i + 1
            if v < 57:
                s += v
            elif v > limit:
                result = s - v
                break
            else:
                s += 2*v
        else:
            result = s
        stopped = i + 1 > limit and i % 3 != 1 and i + 1 >= 57
        emit(f"skip_{n}_{limit}", f"""
act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        if std::int::mod i 3 == 1: ()
        else: out::give (i+1)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 57: total(k (), s+v) else: if v > {limit}: s-v else: total(k (), s+2*v)
    _ -> s
say: total(numbers {n}, 0)
""", result, i+1, count, int(stopped))

    if suite == "edges":
        # Both return paths must unwind the handler even for non-integer answers.
        for n, limit in ((256, 73), (65536, 2157)):
            for tag, cut, done, result in (
                ("unit", "()", "()", "()"),
                ("bit", "s == v", "false", "true"),
                ("false", "s < v", "true", "false"),
            ):
                emit(f"{tag}_{n}_{limit}", f"""
act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < {limit}: total(k (), s+1) else: {cut}
    _ -> {done}
say: (total(numbers {n}, 0), 42)
""", f"({result}, 42)", limit+1, limit+1, 1)
        for n in (63, 64, 129, 2048):
            for limit in (0, 1, n//2, n-1, n):
                first(n, limit)
                first(n, limit, True)
                replies(n, 2*limit)
                replies(n, 2*limit+1)
                mixed(n, limit)
    else:
        n = 65536
        for limit in (0, 127, 128, 2047, 2048, 32768, n-1, n):
            first(n, limit)
        for limit in (257, 4097, 65535, 2*n):
            replies(n, limit)
        mixed(n, 49152)
        first(2048, 1023, True)


if __name__ == "__main__":
    generate(Path(sys.argv[1]), sys.argv[2])
