"""Measure repeated projections on the same balanced nominal type."""
from contextlib import ExitStack
import csv
from pathlib import Path
import runpy
from statistics import median
import subprocess
import sys
import tempfile

from measure import request

ROOT = Path(__file__).resolve().parents[3]
SCALE = ROOT / "notes/verification/2026-12-15-check-types-census/cycle/yumark/scale.py"
EXPECTED = {"status": "ok", "out": "draw: () -> str\n"}


def document(generate, leaves, reads, relay):
    header, doc = generate("infer", leaves).split("our doc () =\n")
    tree, _ = doc.split("my tree = doc()")
    name = tree.strip().splitlines()[-1].strip()
    nodes = tree[:tree.rindex("    " + name + "\n")]
    if relay:
        header += "my doc () =\n" + tree
        nodes, name = "    my tree = doc()\n", "tree"
    uses = "".join(f"    my o{i} = {name}.render (html {{tag:0}})\n" for i in range(reads))
    return f"{header}our draw () =\n{nodes}{uses}    o{reads - 1}\n"


def compare(before, after):
    generate = runpy.run_path(str(SCALE))["generate"]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["binding", "leaves", "reads", "revision", "child_lookups",
                     "evidence_ns", "inspect_ns", "samples_ns"])
    with tempfile.TemporaryDirectory() as root, ExitStack() as stack:
        path = Path(root) / "shared.yu"
        runners = [stack.enter_context(subprocess.Popen(
            [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )) for exe in (before, after)]
        for relay in (False, True):
            for leaves, reads in [(128, 1), (128, 64), (512, 1), (512, 64),
                                  (2048, 1), (2048, 16), (2048, 128)]:
                path.write_text(document(generate, leaves, reads, relay))
                samples = [[], []]
                for trial in range(8):
                    for i in (trial % 2, 1 - trial % 2):
                        stats, _ = request(runners[i], path, EXPECTED)
                        if trial:
                            samples[i].append(stats)
                for i, group in enumerate(samples):
                    visits = {s["constraints"][8] for s in group}
                    expected = 2 * (leaves - 1) * (1 if i else reads)
                    if visits != {expected}:
                        raise ValueError((leaves, reads, i, visits, expected))
                    times = [sum(s["ns"]) for s in group]
                    writer.writerow(["relay" if relay else "local", leaves, reads,
                                     "after" if i else "before", expected,
                                     median(s["ns"][7] for s in group), median(times),
                                     " ".join(map(str, times))])
                sys.stdout.flush()


if __name__ == "__main__":
    compare(*sys.argv[1:])
