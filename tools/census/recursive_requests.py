"""Compare Stream.least and recursive request paths against the normal CLI."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess


LOOP = "act ticks:\n    pub ask: int -> int\nour loop x = loop (ticks::ask x)\n"
LOOP_TYPE = "loop: int -> [ticks] never\n"


def source(seed, replies):
    # Reinstall at every resume. Printing in an arm observes the payload
    # before the next resume. The final arm discards its continuation.
    expression = f"catch loop {seed}: ticks::ask v, k -> "
    for reply in replies:
        expression += f"{{say v; catch k {reply}: ticks::ask v, k -> "
    return LOOP + expression + "v" + "}" * len(replies) + "\n"


def reinstalled(seed, length):
    # The compiled region must return an int despite loop's never result.
    return (LOOP + "our observe (a: [ticks] _) = catch a:\n"
            "    ticks::ask v, k -> {say v; "
            f"if v < {seed + length}: observe (k (v + 1)) else: v}}\n"
            f"observe (loop {seed})\n")


def run(binary, path, recursive):
    ty = subprocess.check_output([binary, "check", "--types", path], text=True, timeout=10)
    observer = "observe: 'a [ticks, 'r] -> ['r, out] ('a | int)\n"
    if ty != LOOP_TYPE + (observer if recursive else ""):
        raise ValueError((path, ty))
    text = subprocess.check_output([binary, "run", "--print-roots", path], text=True, timeout=10)
    match = re.fullmatch(r"((?:\d+\n)*)run roots \[(\d+)\]\n", text)
    if not match:
        raise ValueError((path, text))
    payloads = match[1].splitlines()
    if recursive:
        if not payloads or payloads[-1] != match[2]:
            raise ValueError((path, text))
    else:
        payloads.append(match[2])
    return " ".join(payloads)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    opts = parser.parse_args()
    opts.out.mkdir(parents=True, exist_ok=True)
    requests = []
    actual = []
    modes = []
    for seed in (0, 17, 309):
        for length in (0, 1, 2, 3, 4, 8, 16):
            replies = [(seed * 7 + i * i + 42) % 97 for i in range(length)]
            for mode, text, answers in (
                ("nested", source(seed, replies), replies),
                ("recursive", reinstalled(seed, length), range(seed + 1, seed + length + 1)),
            ):
                path = opts.out / f"{mode}-{seed}-{length}.yu"
                path.write_text(text)
                modes.append(mode)
                requests.append(" ".join(map(str, [seed, *answers])))
                actual.append(run(opts.bin.resolve(), path, mode == "recursive"))
    root = Path(__file__).resolve().parents[2]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (
        env.get("LEAN_PATH"), str(root / "lean/.lake/build/lib/lean"))))
    lean = subprocess.check_output(
        ["lean", "--trust=0", "-DwarningAsError=true", "--run",
         Path(__file__).resolve().with_name("RecursiveRequests.lean")],
        cwd=root / "lean", input="\n".join(requests) + "\n", env=env, text=True, timeout=60)
    rows = list(zip(requests, actual, lean.splitlines(), strict=True))
    with (opts.out / "recursive.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("observer", "seed_and_answers", "rust_payloads", "lean_payloads"))
        writer.writerows((mode, *row) for mode, row in zip(modes, rows, strict=True))
    count = sum(x == y == z for x, y, z in rows)
    print(f"{count}/{len(rows)} matched")
    if not rows or count != len(rows):
        raise SystemExit("inconsistent recursive observations")


if __name__ == "__main__":
    main()
