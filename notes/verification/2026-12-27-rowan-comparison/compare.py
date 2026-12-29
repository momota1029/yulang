"""Run with YULANG_CACHE=off and one CPU. Print JSON lines to stdout."""
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def command(work, task, version, destination, count):
    if task == "edit":
        name = "edit-count" if count else "edit"
        return [work / f"{name}-{version}", destination]
    name = "count" if count else "compile"
    source = f"examples/yumark_{task}/main.yu"
    return [work / f"{name}-{version}", source] + ([] if count else [destination])


def compare(work, temp, task, reverse, thp):
    versions = ("after", "before") if reverse else ("before", "after")
    env = dict(os.environ, YULANG_CACHE="off")
    env.pop("MIMALLOC_ALLOW_THP", None)
    if thp == "off":
        env["MIMALLOC_ALLOW_THP"] = "0"
    expected = (work / f"{task}-before.report").read_bytes()
    digest = hashlib.sha256(expected).hexdigest()
    with ExitStack() as stack:
        children = {}
        for version in versions:
            cmd = command(work, task, version, temp / version, False)
            children[version] = stack.enter_context(
                subprocess.Popen(cmd, env=env, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            )
        try:
            for sample in range(4):
                for pos, version in enumerate(versions[:: -1 if sample % 2 else 1]):
                    proc = children[version]
                    output = temp / version
                    output.unlink(missing_ok=True)
                    print(version, file=proc.stdin, flush=True)
                    label, *times = proc.stdout.readline().split()
                    keys = ["elapsed", "user", "system"]
                    if task == "edit":
                        keys.append("setup")
                    ns = dict(zip(keys, map(int, times), strict=True))
                    if label != version or output.read_bytes() != expected:
                        raise ValueError((task, version, sample))
                    print(json.dumps(dict(task=task, thp=thp, reverse=reverse, sample=sample,
                                          position=pos, version=version, ns=ns, sha256=digest)), flush=True)
        finally:
            for proc in children.values():
                proc.stdin.close()
        for proc in children.values():
            if proc.wait(timeout=15):
                raise RuntimeError(proc.args)


def memory(work, temp, task, version):
    dest = temp / "report"
    cmd = command(work, task, version, dest, True)
    result = subprocess.run(
        ["/usr/bin/time", "-o", temp / "rss", "-f", "%M", *cmd],
        text=True, input=version + "\n", capture_output=True, check=True, timeout=60,
    )
    keys, values, *rest = result.stdout.splitlines()
    counts = dict(zip(keys.split(), map(int, values.split()), strict=True))
    if task == "edit":
        if not rest or dest.read_bytes() != (work / "edit-before.report").read_bytes():
            raise ValueError(version)
    else:
        expected = (work / f"{task}-before.report").read_text().splitlines()[0]
        if counts["control_words"] != int(expected):
            raise ValueError((task, version))
    print(json.dumps(dict(task=task, version=version, **counts,
                          rss_kib=int((temp / "rss").read_text()))), flush=True)


def run(work, mode):
    tasks = ("graphics", "paths", "edit")
    os.environ["YULANG_CACHE"] = "off"
    os.environ.pop("MIMALLOC_ALLOW_THP", None)
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        if mode == "memory":
            for task in tasks:
                for version in ("before", "after"):
                    memory(work, temp, task, version)
        elif mode in ("default", "off"):
            for reverse in (False, True):
                for task in reversed(tasks) if reverse else tasks:
                    compare(work, temp, task, reverse, mode)
        else:
            raise ValueError(mode)


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(), sys.argv[2])
