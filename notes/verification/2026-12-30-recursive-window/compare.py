"""Check every digit after taking the timestamps."""
from pathlib import Path
import csv
import os
import random
import statistics
import subprocess
import sys
import time

D = Path(__file__).resolve().parent
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(20000)


def exact(n):
    if not n:
        return 0, 1
    a, b = exact(n // 2)
    c, d = a * (2*b - a), a*a + b*b
    return (d, c+d) if n % 2 else (c, d)


def source(n):
    code = """use std::time::*
my f n = if n < 2: n else: f(n-1) + f(n-2)
"""
    for i in range(15):
        code += f"""my t{i} = clock::now()
my x{i} = f {n+i}
my u{i} = clock::now()
say x{i}
say: u{i}.epoch_nanos - t{i}.epoch_nanos
"""
    return code


def linear(n):
    start = time.perf_counter_ns()
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a, time.perf_counter_ns() - start


def compare(folder, binary, bases, blocks=3):
    rng = random.Random(20261230)
    folder.mkdir(exist_ok=True)
    print("| 初項 | 処理系 | 中央値 ms | 最短 ms | 最長 ms |")
    print("| ---: | --- | ---: | ---: | ---: |")
    with (folder / "times.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["start", "engine", "pass", "n", "bits", "ns"])
        for n in bases:
            assert 130 <= n <= 65000
            expected = [exact(n+i)[0] for i in range(15)]
            script = folder / f"f{n}.yu"
            script.write_text(source(n))
            cmds = {
                "Yuami": [binary, "run", "--depth", "65536", script],
                "Rust": [folder / "linear", str(n)],
                "Node": ["node", D / "linear.js", str(n)],
                "Python": [sys.executable, "-B", __file__, "--python", str(n)],
            }
            if previous := os.environ.get("YUAMI_PREVIOUS"):
                cmds["previous"] = [previous, *cmds["Yuami"][1:]]
            samples = {k: [] for k in cmds}
            names = list(cmds)
            for block in range(blocks):
                rng.shuffle(names)
                for label in names:
                    p = subprocess.run(cmds[label], check=True, text=True,
                                       stdout=subprocess.PIPE, timeout=45)
                    raw = [int(w) for w in p.stdout.split()]
                    if len(raw) != 30 or raw[::2] != expected:
                        raise ValueError(label, n)
                    for i, ns in enumerate(raw[1::2]):
                        if ns <= 0:
                            raise ValueError(label, n+i, ns)
                        out.writerow([n, label, block, n+i, expected[i].bit_length(), ns])
                        if i >= 5:
                            samples[label].append(ns)
                    f.flush()
            for key, times in samples.items():
                print(f"| {n} | {key} | {statistics.median(times)/1e6:.5f} | "
                      f"{min(times)/1e6:.5f} | {max(times)/1e6:.5f} |", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "--python":
        for start in range(15):
            print(*linear(int(sys.argv[2])+start))
    else:
        compare(Path(sys.argv[1]), sys.argv[2], list(map(int, sys.argv[3:])))
