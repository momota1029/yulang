"""Validate the timed product and compare recursion results and depth errors across CLIs."""
import ast
from functools import cache
from itertools import product
import os
from pathlib import Path
import subprocess
import sys


def run(binary, source, depth=131072):
    proc = subprocess.run([binary, "run", "--depth", str(depth)], timeout=30,
                          input=source.encode(), capture_output=True,
                          env=dict(os.environ, YULANG_CACHE="off"))
    return proc.returncode, proc.stdout, proc.stderr


def check_product(binary):
    body, marker, _ = Path(__file__).with_name("product.yu").read_text().rpartition("\nsay:")
    if not marker:
        raise ValueError("missing result expression in product.yu")
    status, out, err = run(binary, body + "\nsay c\n")
    if status or not out.startswith(b"mat "):
        raise ValueError((status, out[:120], err))
    matrix = ast.literal_eval(out[4:].decode())
    n = 256
    if len(matrix) != n or any(len(row) != n for row in matrix):
        raise ValueError("unexpected result shape")
    # A and B are multiples of 1/256 and 1/128. All partial sums are exact.
    columns = [[k + 2*j - n if k+j < n else k-j for k in range(n)] for j in range(n)]
    for i, row in enumerate(matrix):
        a = [1024 if i == k else i-k for k in range(n)]
        for j, column in enumerate(columns):
            result = sum(x * y for x, y in zip(a, column)) / 32768
            if row[j] != result:
                raise ValueError((i, j, row[j], result))
    print(binary, n * n, "product cells agree with the scaled integer result", flush=True)


def check_blocks(binary):
    # Width 257 crosses a packed panel. With 256 right rows the finite
    # check splits the 257 output rows into groups of 252 and 5.
    source = r"""my run(x: list (list float), y: list (list float)) =
    x.map: \a ->
        my u = vec a
        y.map: \b -> dot u: vec b
my x = (0..<257).map: \i -> (0..<257).map: \k -> (i-k)*1.0
my y = (0..<256).map: \j -> (0..<257).map: \k -> (j+k)*1.0
say: run x y
"""
    status, out, err = run(binary, source)
    if status:
        raise ValueError((status, err))
    rows = ast.literal_eval(out.decode())
    if len(rows) != 257 or any(len(row) != 256 for row in rows):
        raise ValueError("unexpected block shape")
    s1 = sum(range(257))
    s2 = sum(k*k for k in range(257))
    for i, row in enumerate(rows):
        for j, value in enumerate(row):
            want = 257*i*j + (i-j)*s1 - s2
            if value != want:
                raise ValueError((i, j, value, want))
    print(binary, 257*256, "nested map cells agree across block boundaries", flush=True)


def branches(a, b, direction):
    join = "-" if a > b else "+"
    compare, step = ("<", "-") if direction == 1 else (">", "+")

    @cache
    def f(n):
        if direction*n < 0:
            return n
        left, right = f(n - direction*a), f(n - direction*b)
        return left - right if join == "-" else left + right

    calls = [direction * x for x in (-2, 0, 3, 5, 8, 13)]
    source = (f"our f(n:int):int = if n {compare} 0: n "
              f"else: f (n {step} {a}) {join} f (n {step} {b})\n")
    source += "".join(f"say: f ({n})\n" for n in calls)
    return source, "".join(f"{f(n)}\n" for n in calls)


def swaps(divisor):
    # Visit the same tail call with different initial arguments on both
    # sides of the threshold, including a short call after compilation.
    source = f"""my turn (n:int) (x:int) (y:int) (z:int):int =
    if n == 0: x + 3*y + 7*z
    else: turn (n-1) y z (x + builtin::int_div n ({divisor}) + builtin::int_mod (-n) 13)
"""
    results = []
    for n in (0, 8, 8191, 8200, 9001, 121, 12789):
        x, y, z = n+1, 2, 3
        source += f"say: turn {n} {x} {y} {z}\n"
        for i in range(n, 0, -1):
            quotient = (i // abs(divisor)) * (1 if divisor > 0 else -1)
            x, y, z = y, z, x + quotient - i % 13
        results.append(str(x + 3*y + 7*z) + "\n")
    return source, "".join(results)


def counted(step, divisor):
    # Compare the actual output with arbitrary precision even when an
    # intermediate addition or division needs more than 64 signed bits.
    source = f"""my walk (i:int) (s:int):int =
    if i == 0: s
    else: walk (i - ({step})) (s + builtin::int_div (3*i) ({divisor}) - builtin::int_mod (-i) 11)
"""
    results = []
    for count, initial in ((0, 0), (9, 1), (151, -(2**63)), (222, 2**63-1), (9201, 8)):
        source += f"say: walk ({step*count}) ({initial})\n"
        total = initial
        for i in range(step*count, 0, -step):
            q = (abs(3*i) // abs(divisor)) * (-1 if i*divisor < 0 else 1)
            r = (abs(i) % 11) * (-1 if i > 0 else 1)
            total += q - r
        results.append(f"{total}\n")
    return source, "".join(results)


def main(binaries):
    if len(binaries) < 2:
        raise ValueError("pass the baseline and at least one candidate CLI")
    for binary in binaries:
        check_product(binary)
        check_blocks(binary)
    cases = [(*branches(a, b, sign), (131072, 3, 6))
             for a, b, sign in product((1, 2, 3), (1, 2, 4), (1, -1))]
    cases.extend((*swaps(d), (131072, 1)) for d in (-17, -2, 1, 7))
    cases.extend((*counted(step, divisor), (131072, 1))
                 for step, divisor in product((-3, 1, 4), (-9, 2, 15)))
    checks = 0
    for source, answer, depths in cases:
        for depth in depths:
            reference = run(binaries[0], source, depth)
            if depth == 131072 and reference != (0, answer.encode(), b""):
                raise ValueError((source, answer, reference))
            for binary in binaries[1:]:
                actual = run(binary, source, depth)
                if actual != reference:
                    raise ValueError((binary, source, depth, actual, reference))
            checks += 1
    print(checks, "recursion cases agree across", len(binaries), "builds")


if __name__ == "__main__":
    main(sys.argv[1:])
