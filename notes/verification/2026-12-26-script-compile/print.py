"""Measure one end-to-end PDF in a fresh process, including peak RSS (Linux)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile
import time

SOURCE = Path("examples/yumark_paths/main.yu")


def render(binary, output, log):
    output.unlink(missing_ok=True)
    args = [str(binary), "--flow", str(SOURCE), str(output)]
    actions = []
    if log is not None:
        args.insert(1, "--timings")
        actions.append((os.POSIX_SPAWN_DUP2, log.fileno(), 2))
    start = time.monotonic_ns()
    pid = os.posix_spawn(args[0], args, os.environ, file_actions=actions)
    _, status, usage = os.wait4(pid, 0)
    wall = time.monotonic_ns() - start
    if status:
        raise RuntimeError(f"{binary} exited with {os.waitstatus_to_exitcode(status)}")
    cpu = round((usage.ru_utime + usage.ru_stime) * 1e9)
    values = dict(cpu_ns=cpu, wall_ns=wall, rss_kib=usage.ru_maxrss)
    if log is not None:
        log.seek(0)
        [times] = [json.loads(s.removeprefix("timings_ns ")) for s in log
                   if s.startswith("timings_ns ")]
        values["stages_ns"] = dict(times)
        log.seek(0)
        log.truncate()
    return output.read_bytes(), values


def compare(builds, output, log):
    expected = None
    for sample in range(6 if log is not None else 4):
        order = reversed(builds) if sample % 2 else builds
        for position, (tag, binary) in enumerate(order):
            data, values = render(binary, output, log)
            if expected is None:
                expected = data
            if not data or data != expected:
                raise ValueError("PDF changed")
            print(json.dumps(dict(sample=sample, position=position, build=tag,
                                  bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                                  **values)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--stages", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryFile(mode="w+") as log:
        compare([("before", args.before), ("after", args.after)], Path(folder) / "test.pdf",
                log if args.stages else None)
