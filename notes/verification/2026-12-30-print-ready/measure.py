"""Time the unmodified CLI entry points up to the render callback."""
import csv
from hashlib import sha256
import os
from pathlib import Path
import random
import resource
from statistics import median
import subprocess
import sys


def run(root, articles, base, candidate, rounds, suite):
    assert len(os.sched_getaffinity(0)) == 1
    assert suite in ("all", "compile") and rounds > 0 and rounds % 2 == 0
    root.mkdir()
    cases = ["short", "paper", "math", "long"]
    modes = ["off", "cold", "same", "edit"] if suite == "all" else ["off"]
    rng = random.Random(173)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("case trial engine mode prelude_ns prepare_ns compile_ns ready_ns user_us sys_us words literals saved".split())
    words = {}
    literals = {}

    def sample(name, k, tag, mode):
        folder = root/name/tag/mode
        folder.mkdir(parents=True, exist_ok=True)
        text = (articles/name/"article.yu").read_text()
        if k < 0:
            assert text.count("Notes on intervals") == 1
            text = text.replace("Notes on intervals", "Proof of intervals")
        path = folder/"article.yu"
        path.write_text(text)
        stamp = 10**18
        os.utime(path, ns=(stamp, stamp))
        cache = folder/(f"fresh-{k}" if mode == "cold" else "cache")
        cache.mkdir(mode=0o700, exist_ok=True)
        env = dict(os.environ, XDG_CACHE_HOME=str(cache))
        for key in ("MIMALLOC_ALLOW_THP", "MIMALLOC_PURGE_DELAY", "YUAMI_CACHE", "YULANG_CACHE"):
            env.pop(key, None)
        if mode == "off":
            env.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        exe = base if tag == "A" else candidate
        start = resource.getrusage(resource.RUSAGE_CHILDREN)
        p = subprocess.run([exe], cwd=folder, env=env, capture_output=True, timeout=90, check=True)
        end = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert not p.stderr, p.stderr[:200]
        line, body = p.stdout.split(b"\n", 1)
        prelude, prepare, compile_ns, size = map(int, line.split())
        assert prelude > 0 and compile_ns > 0 and size > 0
        ready = prelude + prepare + compile_ns
        images = list(cache.rglob("*.yuc"))
        hit = False
        if mode != "off":
            image, = images
            hit = image.stat().st_mtime_ns == stamp
            assert hit == ((mode == "same" and k > 0) or (mode == "edit" and k >= 0))
            os.utime(image, ns=(stamp, stamp))
        else:
            assert not images
        if k >= 0:
            assert literals.setdefault(name, body) == body
            # Input windows can change the program size. Compare fresh and
            # restored variants of each representation separately.
            slot = name, tag, mode != "off"
            assert words.setdefault(slot, size) == size, (slot, size, words[slot])
            writer.writerow([name, k, tag, mode, prelude, prepare, compile_ns, ready,
                             round(1e6*(end.ru_utime-start.ru_utime)),
                             round(1e6*(end.ru_stime-start.ru_stime)), size,
                             sha256(body).hexdigest(), int(hit)])
            sys.stdout.flush()

    if "edit" in modes:
        for case in cases:
            sample(case, -1, "B", "edit")
    jobs = [(case, mode) for case in cases for mode in modes]
    start = {case: rng.getrandbits(1) for case in cases}
    for trial in range(rounds+1):
        rng.shuffle(jobs)
        for case, mode in jobs:
            if mode == "off":
                for tag in ("AB" if (start[case]+trial) % 2 else "BA"):
                    sample(case, trial, tag, mode)
            else:
                sample(case, trial, "B", mode)


def show(path):
    with path.open() as f:
        samples = [row for row in csv.DictReader(f) if int(row["trial"]) > 0]
    print("case engine mode n prelude prepare compile ready min max user sys")
    for group in sorted({(r["case"], r["engine"], r["mode"]) for r in samples}):
        rows = [r for r in samples if (r["case"], r["engine"], r["mode"]) == group]
        def ms(label, f=median):
            return round(f(int(r[label]) for r in rows)/(1000 if label.endswith("_us") else 10**6), 3)
        print(*group, len(rows), ms("prelude_ns"), ms("prepare_ns"), ms("compile_ns"),
              ms("ready_ns"), ms("ready_ns", min), ms("ready_ns", max), ms("user_us"), ms("sys_us"))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        show(Path(sys.argv[1]))
    else:
        run(*[Path(a).resolve() for a in sys.argv[1:5]], int(sys.argv[5]), sys.argv[6])
