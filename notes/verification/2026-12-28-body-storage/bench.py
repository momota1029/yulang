"""Keep both workers on the same CPU. Pass in a timeout via the parent shell."""
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def compare(root, task, candidate, mode, font, reverse):
    versions = dict(before="before", after=candidate)
    labels = list(versions)
    if reverse:
        labels.reverse()
    expected = None
    workers = {}
    with ExitStack() as stack:
        for label in labels:
            version = versions[label]
            output = root / f"{task}-{mode}-{version}.out"
            src = f"examples/yumark_{task}/main.yu"
            args = [root / f"{version}-{mode}", src, output]
            if mode == "run":
                args.append(font)
            process = stack.enter_context(subprocess.Popen(
                args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
            ))
            if process.stdout.readline().strip() != "ready":
                raise RuntimeError((task, mode, label))
            workers[label] = process, output
        rows = []
        for i in range(25):
            row = dict(sample=i, first=labels[i % 2])
            for label in labels[::1 if i % 2 == 0 else -1]:
                process, output = workers[label]
                print(i, file=process.stdin, flush=True)
                times = list(map(int, process.stdout.readline().split()))
                assert len(times) == (2 if mode == "compile" else 1)
                data = output.read_bytes()
                if expected is None:
                    expected = data
                assert expected and expected == data, (task, mode, i, label)
                row[label] = times
            rows.append(row)
        for process, output in workers.values():
            process.stdin.close()
            if process.wait(timeout=15):
                raise RuntimeError((output, process.returncode))
    print(json.dumps(dict(task=task, mode=mode, bytes=len(expected),
                          sha256=sha256(expected).hexdigest(), ns=rows)), flush=True)


if __name__ == "__main__":
    root, candidate, font, *flags = sys.argv[1:]
    for j, task in enumerate(("paths", "graphics")):
        for i, mode in enumerate(("compile", "run")):
            compare(Path(root), task, candidate, mode, font, (j + i + len(flags)) % 2)
