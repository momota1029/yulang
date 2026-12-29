"""Cross-check strided, signed recurrences and piecewise affine rectangles."""
import ast
from itertools import product
import operator
import sys

from verify_native import run


def quotient(x, y):
    q = abs(x) // abs(y)
    return -q if (x < 0) != (y < 0) else q


def folds():
    for stride, divisor, scale in product((-7, 3), (-127, 11), (-5, 8)):
        # Overstep the boundary. Use a small seed and seeds for which
        # an intermediate addition can overflow.
        start = -stride * 179 + 1
        stop = stride * 233 - 1
        op = ">" if stride < 0 else "<"
        source = f"""my loop (i:int) (s:int):int =
    if i {op} ({stop}): loop (i+({stride})) (s + builtin::int_div (i*({scale})) ({divisor}) - builtin::int_mod i (-29) + i)
    else: s
"""
        results = []
        for total in (13, 2**63 - 1, -(2**63)):
            source += f"say: loop ({start}) ({total})\n"
            for i in range(start, stop, stride):
                rem = i - quotient(i, -29) * -29
                total += quotient(i * scale, divisor) - rem + i
            results.append(str(total))
        yield source, ("\n".join(results) + "\n").encode()


def grids():
    # Cover both sides of the width threshold, partial blocks, a capture,
    # negative origins, and rows with no solution to the equality.
    for width, (op, compare) in product((15, 16, 129), (
        ("==", operator.eq), ("<", operator.lt), (">", operator.gt),
    )):
        source = fr"""my rows (c:int) = ((-8)..<11).map: \i -> ((-9)..<{width - 9}).map: \j ->
    if i+c*j {op} 5: (2*i-j)*(-0.125) else: (j-i)*0.25
say: rows (-2)
"""
        rows = [[(2*i-j)*-0.125 if compare(i-2*j, 5) else (j-i)*0.25
                 for j in range(-9, width-9)] for i in range(-8, 11)]
        yield source, rows


def main(binaries):
    if len(binaries) < 2:
        raise ValueError("pass the baseline and at least one candidate CLI")
    sums = cells = 0
    for source, expected in folds():
        for binary in binaries:
            actual = run(binary, source, 1)
            if actual != (0, expected, b""):
                raise ValueError((binary, source, actual, expected))
        sums += expected.count(b"\n")
    for source, expected in grids():
        reference = None
        for binary in binaries:
            result = run(binary, source)
            status, out, err = result
            if status or err or (reference is not None and result != reference):
                raise ValueError((binary, source, result))
            reference = result
            actual = ast.literal_eval(out.decode())
            if actual != expected:
                raise ValueError((binary, source, "grid mismatch"))
        cells += sum(map(len, expected))
    print(sums, "signed sums and", cells, "grid cells agree across", len(binaries), "builds")


if __name__ == "__main__":
    main(sys.argv[1:])
