"""Compare Rust's published singleton rows with executable Lean inference.

The generated expressions contain a record of distinct unit thunks,
possibly under several owners. Construction order varies independently
of declaration order. The Lean side checks the normalized body at the
unit type and verifies that exactly the selected operation is required.
"""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess
import sys


def source(count, depth, reverse):
    lines = []
    fields = []
    values = []
    for i in range(count):
        lines += [f"act effect{i}:", "    pub ask: () -> ()",
                  f"my thunk{i} () = effect{i}::ask()"]
        fields.append(f"slot{i}: () -> [effect{i}] ()")
        values.append(f"slot{i}:thunk{i}")
    lines.append("struct layer0 { " + ", ".join(fields) + " }")
    if reverse:
        values.reverse()
    value = "layer0 {" + ", ".join(values) + "}"
    for i in range(depth):
        lines.append(f"struct layer{i+1} {{ wrapped:layer{i} }}")
        value = f"layer{i+1} {{wrapped:{value}}}"
    for i in range(count):
        lines += [f"our run{i} () =", f"    my stored = {value}",
                  f"    stored{'.wrapped' * depth}.slot{i}()"]
    return "\n".join(lines) + "\n"


def probe(count):
    # Each arm records the operation without resuming. A normal return
    # must be distinguishable from every operation, including key zero.
    lines = []
    for i in range(count):
        lines.append(f"my probe{i} () = catch run{i}():")
        lines.extend(f"    effect{j}::ask(), k -> {j + 1}" for j in range(count))
        lines.append("    _ -> 0")
    calls = ", ".join(f"probe{i}()" for i in range(count))
    lines.append(f"({calls})" if count > 1 else calls)
    return "\n".join(lines) + "\n"


def runtime_keys(binary, path, count):
    driver = path.with_suffix(".probe.yu")
    driver.write_text(path.read_text() + probe(count))
    result = subprocess.run([binary, "run", "--print-roots", driver], text=True,
                            capture_output=True, timeout=20, check=True)
    values = ", ".join([r"([0-9]+)"] * count)
    if count > 1:
        values = r"\(" + values + r"\)"
    match = re.fullmatch(r"run roots \[" + values + r"\]\n", result.stdout)
    if not match:
        raise ValueError((driver, result.stdout))
    return [int(v) - 1 for v in match.groups()]


def measure(binary, root, count, depth, reverse):
    path = root / f"fields-{count}-{depth}-{int(reverse)}.yu"
    path.write_text(source(count, depth, reverse))
    run = subprocess.run([binary, "check", "--types", path], text=True,
                         capture_output=True, timeout=20, check=True)
    observed = run.stdout.splitlines()
    if len(observed) != count:
        raise ValueError((path, observed))
    actual = runtime_keys(binary, path, count)
    for i, text in enumerate(observed):
        hit = re.fullmatch(rf"run{i}: \(\) -> \[effect([0-9]+)\] \(\)", text)
        if not hit:
            raise ValueError((path, text))
        yield (path.name, text, count, depth, i, int(hit[1]), actual[i])


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("out", type=Path)
    args.add_argument("--bin", type=Path, required=True)
    options = args.parse_args()
    options.out.mkdir(parents=True, exist_ok=True)
    rows = [row for count in (1, 2, 4) for depth in (0, 1, 2)
            for reverse in ([False, True] if count > 1 else [False])
            for row in measure(options.bin.resolve(), options.out, count, depth, reverse)]
    root = Path(__file__).resolve().parents[2]
    payload = "".join(" ".join(map(str, row[2:6])) + "\n" for row in rows)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (
        env.get("LEAN_PATH"), str(root / "lean/.lake/build/lib/lean"))))
    result = subprocess.run(["lean", "--trust=0", "-DwarningAsError=true", "--run",
                             str(Path(__file__).with_name("FieldRows.lean").resolve())],
                            cwd=root / "lean", env=env, input=payload, text=True,
                            capture_output=True, timeout=120)
    if result.returncode:
        sys.exit(result.stdout + result.stderr)
    verdicts = [verdict if row[-1] == row[-2] else "wrong-runtime-request"
                for row, verdict in zip(rows, result.stdout.splitlines(), strict=True)]
    with (options.out / "agreement.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("file", "rust_type", "width", "depth", "slot", "key", "runtime_key", "lean"))
        for row, verdict in zip(rows, verdicts, strict=True):
            writer.writerow((*row, verdict))
    print(f"{verdicts.count('agree')}/{len(rows)} matched")
    if not rows or set(verdicts) != {"agree"}:
        sys.exit("unverified or mismatched field rows")


if __name__ == "__main__":
    main()
