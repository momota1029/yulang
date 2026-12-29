"""Compare a cold print and fresh edit sessions. Emit JSON Lines on success."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/census"))
from yumark_session import timings


def revisions(task, text):
    yield "open", text
    if task == "paths":
        yield "text", text.replace("七歩の順を逆にすると", "七歩を逆の順にすると")
    else:
        caption = text.replace("波の高さをそのまま縦軸", "波の高さを直接縦軸")
        yield "text", caption
        yield "code", caption.replace("frequency = 4", "frequency = 3")


def check(expected, name, pdf, mapping):
    data = pdf.read_bytes()
    if not data or data != expected.setdefault(name, data):
        raise ValueError(f"{name} PDF differs")
    if mapping is not None and mapping != expected.setdefault(name + "_map", mapping):
        raise ValueError(f"{name} source map differs")
    return dict(revision=name, bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def children_ns():
    import resource

    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1e9)


def editor_clock(pid):
    # Read the child's process clock at each reply while it waits for input.
    import ctypes
    from time import clock_gettime_ns

    clock = ctypes.c_int()
    error = ctypes.CDLL(None).clock_getcpuclockid(pid, ctypes.byref(clock))
    if error:
        raise OSError(error, "clock_getcpuclockid")
    return lambda: clock_gettime_ns(clock.value)


def run(binary, changes, source, pdf, expected, single, cpu):
    source.write_text(changes[0][1])
    pdf.unlink(missing_ok=True)
    flow = ["--flow", source, pdf]
    if single:
        if cpu:
            before = children_ns()
        start = perf_counter_ns()
        proc = subprocess.run([binary, "--timings", *flow], check=True, text=True,
                              capture_output=True, timeout=90)
        wall = perf_counter_ns() - start
        [ns] = timings(proc.stderr)
        if cpu:
            ns["cpu"] = children_ns() - before
        return [dict(check(expected, "print", pdf, None), ns=dict(ns, wall=wall))]

    records = []
    with tempfile.TemporaryFile(mode="w+") as log:
        args = [binary, "--session", "--timings", "--map", *flow]
        start = perf_counter_ns()
        with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=log, text=True) as proc:
            if cpu:
                clock = editor_clock(proc.pid)
                before = 0
            for i, (name, text) in enumerate(changes):
                if i:
                    source.write_text(text)
                    pdf.unlink()
                    if cpu:
                        before = clock()
                    start = perf_counter_ns()
                proc.stdin.write("build\n")
                proc.stdin.flush()
                line = proc.stdout.readline()
                wall = perf_counter_ns() - start
                if cpu:
                    elapsed = clock() - before
                answer = json.loads(line)
                if not answer["ok"]:
                    raise ValueError(answer["error"])
                result = check(expected, name, pdf, answer["map"])
                records.append(dict(result, reused=answer["reused"],
                                    paragraphs=answer["reused_paragraphs"], wall=wall))
                if cpu:
                    records[-1]["cpu"] = elapsed
            proc.stdin.close()
            if proc.wait(timeout=30):
                raise RuntimeError("session failed")
        log.seek(0)
        for row, ns in zip(records, timings(log.read()), strict=True):
            if cpu:
                ns["cpu"] = row.pop("cpu")
            row["ns"] = dict(ns, wall=row.pop("wall"))
    if len({row["sha256"] for row in records}) != len(changes):
        raise ValueError("an edit produced the same PDF")
    return records


def compare(task, builds, work, cpu):
    folder = work / task
    shutil.copytree(ROOT / "examples" / f"yumark_{task}", folder)
    source = folder / "main.yu"
    pdf = work / "output.pdf"
    changes = list(revisions(task, source.read_text()))
    expected = {}
    for single in ([True, False] if task == "paths" else [False]):
        for sample in range(6 if cpu else 4):
            order = ["before", "after"]
            if sample % 2:
                order.reverse()
            for position, name in enumerate(order):
                for row in run(builds[name], changes, source, pdf, expected, single, cpu):
                    print(json.dumps(dict(task=task, sample=sample, position=position,
                                          build=name, **row)), flush=True)
    if task == "paths" and expected["print"] != expected["open"]:
        raise ValueError("session and ordinary print differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=("paths", "graphics"))
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--cpu", action="store_true",
                        help="Linux process CPU clocks and five measured pairs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        compare(args.task, vars(args), Path(directory), args.cpu)
