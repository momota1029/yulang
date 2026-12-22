"""Compare polymorphic numeric uses with Script via cps_compare --coverage."""

from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory


FLOATS = (
    "(-0.0)", "0.0", "0.5", "1.0", "(-1.0)", "3.0", "9007199254740992.0",
    "(0.0/0.0)", "(1.0/0.0)", "((-1.0)/0.0)",
)
INTS = (
    "0", "1", "(-1)", "9", "9007199254740993", "9223372036854775807",
    "(-9223372036854775808)", "9223372036854775809",
)


def expression(rng, names, depth):
    if not depth or rng.random() < 0.20:
        return rng.choice(names)
    op = rng.choice("+-*/")
    left = expression(rng, names, depth - 1)
    right = expression(rng, names, depth - 1)
    return f"({left} {op} {right})"


def programs(mixed):
    """Keep source generation independent of the implementation under test."""
    rng = Random(2401322 if mixed else 20261222)
    inputs = ["x", "y", "1", "2.0", "0"] if mixed else ["x", "y"]
    for i in range(720 if mixed else 512):
        test = rng.choice([">", "==", "<"])
        lines = ["my score x y ="]
        if i % 4 == 0:
            body = expression(rng, ["v", "x", "y"], 2)
            lines.append(f"    my shift v = {body}")
            lines.append(f"    my p = shift {expression(rng, inputs, 1)}")
        else:
            lines.append(f"    my p = {expression(rng, inputs, 3)}")
        scope = inputs + ["p"]
        yes = expression(rng, scope, 2)
        no = expression(rng, scope, 2)
        lines.append(f"    my a = if p {test} x: {yes} else: {no}")
        tail = expression(rng, scope + ["a"], 2)
        prefix = "a,p,a + a,a * a + p," if mixed else "a,p,"
        lines.append(f"    ({prefix}{tail})")
        callee = "score"
        if mixed:
            if i % 3 == 1:
                lines.extend(["my relay x y = score x y", "my other a b = relay a b"])
                callee = "other"
            elif i % 3 == 2:
                lines.append("my f = score")
                callee = "f"
            calls = [(INTS, INTS), (FLOATS, INTS), (INTS, FLOATS), (FLOATS, FLOATS)]
            rng.shuffle(calls)
        else:
            calls = [(FLOATS, FLOATS)] * 3 + [(INTS, INTS)] * 2
        for xs, ys in calls:
            lines.append(f"say: {callee} {rng.choice(xs)} {rng.choice(ys)}")
        yield "\n".join(lines) + "\n"


def main(bench):
    status = 0
    with TemporaryDirectory() as directory:
        for mixed, group in [(False, "uniform"), (True, "mixed")]:
            paths = []
            for i, text in enumerate(programs(mixed)):
                path = Path(directory) / f"{group}-{i:03d}.yu"
                path.write_text(text, encoding="utf-8")
                paths.append(path)
            result = subprocess.run([bench, "--coverage", *paths], capture_output=True, text=True)
            print(group, result.stdout.splitlines()[-1] if result.stdout else "no summary")
            if result.returncode:
                print(result.stderr, file=sys.stderr)
                for path in paths:
                    if str(path) in result.stderr:
                        print(path.name, path.read_text(encoding="utf-8"), file=sys.stderr)
                        break
                status = result.returncode
    return status


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 2026-12-22-cps-promotions.py path/to/cps_compare")
    sys.exit(main(sys.argv[1]))
