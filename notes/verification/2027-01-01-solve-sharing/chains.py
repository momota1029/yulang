"""A string cap determines the preceding replacement, one step per wave."""

import sys
from pathlib import Path


def program(n, call):
    names = [f"x{i}" for i in range(n)] + [f"k{i}" for i in range(n)]
    args = ", ".join(names)
    if call:
        args = "(" + args + ")"
    lines = [f"our chain({args}) = {{"]
    lines.extend(f"my $s{i} = x{i}" for i in range(n))
    lines.append(f'my $s{n} = "abc"')
    lines.extend(f"&s{i + 1}[k{i}] = $s{i}" for i in range(n))
    lines.extend([f"$s{n}" if call else "$s0", "}"])
    if call:
        values = ['"z"'] * n + ["(0..<1)"] * n
        lines.append("say: chain: (" + ",".join(values) + ")")
    return "\n".join([*lines, ""])


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True)
    for size in (4, 16, 32, 64, 128, 256, 512):
        (out / f"write_{size:03}.yu").write_text(program(size, False))
        (out / f"callwrite_{size:03}.yu").write_text(program(size, True))
