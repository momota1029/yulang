"""Compare nominal writes, projections and anonymous display with Lean."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess


def measure(binary, out, width, reverse, key):
    path = out / f"write-{width}-{reverse}-{key}.yu"
    names = list(range(width))
    if reverse:
        names.reverse()
    decl = ", ".join(f"f{i}:int" for i in names)
    init = ", ".join(f"f{i}:{i}" for i in reversed(names))
    record = ", ".join(f"f{i}:p.f{i}" for i in names)
    reads = ", ".join(f"p.f{i}" for i in range(width))
    path.write_text(f"""struct point {{ {decl} }}
our changed () =
    my $p = point {{ {init} }}
    &p.f{key} = 99
    $p
my p = changed()
say {{{record}}}
({reads})
""")
    types = subprocess.check_output([binary, "check", "--types", path], text=True, timeout=15)
    if types != "changed: () -> point\n":
        raise ValueError((path, types))
    result = subprocess.check_output([binary, "run", "--print-roots", path], text=True, timeout=15)
    match = re.fullmatch(r"([^\n]+)\nrun roots \[\(\), \(([\d, ]+)\)\]\n", result)
    if not match:
        raise ValueError((path, result))
    values = match[2].split(", ")
    for i, val in zip(range(width), values, strict=True):
        yield (width, reverse, key, i, f"{val} {match[1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    opts = parser.parse_args()
    opts.out.mkdir(parents=True, exist_ok=True)
    rows = [row for width in (2, 3, 4) for reverse in (0, 1) for key in range(width)
            for row in measure(opts.bin.resolve(), opts.out, width, reverse, key)]
    root = Path(__file__).resolve().parents[2]
    data = "".join(" ".join(map(str, row[:4])) + "\n" for row in rows)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (
        env.get("LEAN_PATH"), str(root / "lean/.lake/build/lib/lean"))))
    lean = subprocess.check_output(
        ["lean", "--trust=0", "-DwarningAsError=true", "--run",
         Path(__file__).resolve().with_name("RecordWrites.lean")],
        text=True, input=data, env=env, timeout=60, cwd=root / "lean")
    results = [(*row, expected) for row, expected in zip(rows, lean.splitlines(), strict=True)]
    with (opts.out / "writes.csv").open("w", newline="") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(("width", "reverse", "write", "read", "rust", "lean"))
        writer.writerows(results)
    matched = sum(row[-1] == row[-2] for row in results)
    print(f"{matched}/{len(results)} matched")
    if not results or matched != len(results):
        raise SystemExit("unverified or mismatched updated fields")


if __name__ == "__main__":
    main()
