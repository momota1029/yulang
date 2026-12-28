"""Time repeated executions, keeping worker order balanced within each group."""
import csv
from contextlib import ExitStack
from pathlib import Path
import random
import subprocess
import sys

COUNT = 192
TASKS = ("paths", "graphics")


def measure(root, font, version, tasks=TASKS, source_path="examples/yumark_{}/main.yu"):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("task", "block", "first", "before_0", "before_1", "after_0", "after_1"))
    for task in tasks:
        names = ["before", version]
        source = source_path.format(task)
        orders = [0, 1] * (COUNT // 2)
        random.Random(20261229).shuffle(orders)
        with ExitStack() as stack:
            workers = []
            expected = None
            for name in names:
                output = root / f"{task}-repeat-{name}.out"
                proc = stack.enter_context(subprocess.Popen(
                    [root / f"{name}-run", source, output] + ([font] if font else []),
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                ))
                workers.append((proc, output))
                assert proc.stdout.readline() == "ready\n"
            for block, start in enumerate([0, 1, *orders], -2):
                values = [[], []]
                for i in (start, 1 - start, 1 - start, start):
                    proc, output = workers[i]
                    output.unlink(missing_ok=True)
                    print(block, file=proc.stdin, flush=True)
                    ns = int(proc.stdout.readline())
                    assert ns > 0
                    data = output.read_bytes()
                    if expected is None:
                        expected = data
                    assert data and expected == data, (task, names[i], block)
                    values[i].append(ns)
                out.writerow([task, block, start, *values[0], *values[1]])
            for proc, _ in workers:
                proc.stdin.close()
                assert proc.wait() == 0


if __name__ == "__main__":
    measure(Path(sys.argv[1]), sys.argv[2], sys.argv[3])
