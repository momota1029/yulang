"""Compare four builds of the same VM, controlling order and checking every command byte."""
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import sys

VERSIONS = ("before", "slim", "live", "pair")
TASKS = ("paths", "graphics")


def order(seed, versions=VERSIONS):
    # One warm-up, then six balanced 4 x 4 squares. Each position and
    # ordered pair of neighbours occurs exactly once in each square.
    rng = random.Random(seed)
    yield versions
    for _ in range(6):
        labels = rng.sample(versions, 4)
        for i in rng.sample(range(4), 4):
            yield tuple(labels[(i + j) % 4] for j in (0, 1, 3, 2))


def run(root, task, font, mode, start, versions=VERSIONS):
    workers = {}
    expected = None
    with ExitStack() as stack:
        for v in (versions if start == 0 else versions[::-1]):
            dest = root / (v + ".out")
            cmd = [root / (v + "-" + mode), f"examples/yumark_{task}/main.yu", dest, font]
            child = stack.enter_context(subprocess.Popen(
                cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
            if child.stdout.readline().strip() != "ready":
                raise RuntimeError((task, v))
            workers[v] = child, dest
        seed = 20261228 + start * 2 + TASKS.index(task)
        samples = []
        for i, labels in enumerate(order(seed, versions)):
            row = {}
            for v in labels:
                process, output = workers[v]
                output.unlink(missing_ok=True)
                print(i, file=process.stdin, flush=True)
                values = list(map(int, process.stdout.readline().split()))
                assert len(values) == (4 if mode == "heap" else 1)
                data = output.read_bytes()
                if expected is None:
                    expected = data
                assert data and data == expected, (task, mode, v, i)
                row[v] = values
            samples.append(row)
            if mode == "heap":
                break
        for v, (process, _) in workers.items():
            process.stdin.close()
            if process.wait(timeout=15):
                raise RuntimeError((task, mode, v))
    print(json.dumps(dict(task=task, mode=mode, seed=seed, samples=samples, bytes=len(expected),
                          sha256=sha256(expected).hexdigest())), flush=True)


if __name__ == "__main__":
    workers, font, mode, start = sys.argv[1:]
    for task in (TASKS if int(start) == 0 else TASKS[::-1]):
        run(Path(workers), task, font, mode, int(start))
