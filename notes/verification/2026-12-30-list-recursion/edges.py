"""Compare unsorted, odd, shortened and duplicate-heavy list traversals."""
import ast
import operator
import os
from pathlib import Path
import subprocess
import sys

SOURCE = """my cut(n: int, xs: list int, out: list int): (list int, list int) =
    if n == 0: (out,xs)
    else: case xs:
        [] -> (out,[])
        [x, ..rest] -> cut(n-1,rest,out+[x])
my walk(a: list int, b: list int, out: list int): list int = case (a,b):
    ([], _) -> out+b
    (_, []) -> out+a
    ([x, ..xs], [y, ..ys]) ->
        if {test}: walk(xs,b,out+[x])
        else: walk(a,ys,out+[y])
my divide(n: int, xs: list int): list int =
    if n < {stop}: xs
    else:
        my m = std::int::div n {divisor}
        my (a,b) = cut(m,xs,[])
        walk({args},[])
"""


def reference(n, xs, stop, divisor, flip, first):
    if n < stop:
        return xs
    m = n // divisor
    a = reference(m, xs[:m], stop, divisor, flip, first)
    b = reference(n-m, xs[m:], stop, divisor, flip, first)
    if flip:
        a, b = b, a
    out = []
    i = j = 0
    while i < len(a) and j < len(b):
        if first(a[i], b[j]):
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    return out + a[i:] + b[j:]


def compare(folder, bins):
    folder.mkdir(exist_ok=True)
    samples = []
    for n in [0, 1, 2, 7, 15, 16, 17, 32, 63, 128, 255]:
        xs = [(i * 11 + i*i) % 31 - 15 for i in range(n)]
        samples.append((n, xs))
        if n >= 16:
            samples.extend([(n-2, xs), (n+2, xs), (n, [2]*n), (n, xs[::-1])])
    tests = [("x < y", operator.lt), ("y < x", operator.gt),
             ("x == y", operator.eq), ("x > y", operator.gt)]
    for k, (test, first) in enumerate(tests):
        for stop, divisor, flip in [(2, 2, False), (3, 3, True), (5, 2, False)]:
            args = ["divide(m,a)", "divide(n-m,b)"]
            if flip:
                args.reverse()
            source = SOURCE.format(test=test, stop=stop, divisor=divisor, args=",".join(args))
            expected = []
            for n, xs in samples:
                source += f"say: divide({n},{xs})\n"
                expected.append(reference(n, xs, stop, divisor, flip, first))
            path = folder / f"test-{k}-{stop}.yu"
            path.write_text(source)
            for binary in bins:
                got = subprocess.run([binary, "run", "--depth", "65536", path],
                                     check=True, timeout=120, text=True, stdout=subprocess.PIPE)
                outputs = [ast.literal_eval(row) for row in got.stdout.splitlines()]
                if outputs != expected:
                    raise ValueError((path.name, Path(binary).parent.name))
            print(path.name, len(expected), len(bins), "ok", flush=True)


if __name__ == "__main__":
    os.environ.update(YULANG_CACHE="off", YUAMI_CACHE="off")
    compare(Path(sys.argv[1]), sys.argv[2:])
