"""Measure projections of repeated Read(d, k) calls with identical public types."""
from contextlib import ExitStack
import csv
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

from measure import request

EXPECTED = {"status": "ok", "out": "helper: 'a -> 'b -> 'c where 'a: Read('b, item = 'c)\n"}


def document(count):
    return ("role Read 'a 'k:\n    type item\n    our a.read: 'k -> item\n"
            "our helper d k =\n"
            + "".join(f"    my x{i} = d.read k\n" for i in range(count - 1))
            + "    d.read k\n")


def commands(count):
    return ("struct cmd 'k 'v {format:'k}\n"
            "role Read 'a 'k:\n    type item\n    our a.read: cmd 'k item -> item\n"
            "struct node {v:int}\nstruct key {n:int}\n"
            "our request (): cmd key node = cmd {format:key {n:1}}\n"
            "our helper(doc:'doc): node =\n    where 'doc: Read key\n"
            + "".join(f"    my x{i} = doc.read (request())\n" for i in range(count - 1))
            + "    doc.read (request())\n")


def compare(before, after, mode="plain"):
    if mode not in ("plain", "commands"):
        raise ValueError("expected plain or commands")
    generate = commands if mode == "commands" else document
    expected = ({"status": "ok", "out": "request: () -> cmd(key, node)\n"
                 "helper: 'a -> node where 'a: Read(key, item = node)\n"}
                if mode == "commands" else EXPECTED)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["reads", "before_ns", "after_ns"])
    with tempfile.TemporaryDirectory() as root, ExitStack() as stack:
        path = Path(root) / "reads.yu"
        runners = [stack.enter_context(subprocess.Popen(
            [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )) for exe in (before, after)]
        for count in (4, 32, 128, 256, 512, 1024):
            path.write_text(generate(count))
            samples = [[], []]
            for trial in range(10):
                for i in (trial % 2, 1 - trial % 2):
                    report, _ = request(runners[i], path, expected)
                    if trial:
                        samples[i].append(sum(report["ns"][1:5]))
            writer.writerow([count, *map(median, samples)])


if __name__ == "__main__":
    compare(*sys.argv[1:])
