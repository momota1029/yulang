"""Measure a CLI with phase markers. Verify results after each process exits."""
import csv
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
from time import monotonic_ns


cases = ("paper", "long", "math", "short")
modes = ("cold", "off", "same", "edit")
outer = "options prelude restore compiled fonts execute pdf cleanup".split()
inner = "parse link literals body load headers roles declarations statements group methods layouts assembly code".split()
scopes = "rows component align joins width values dictionaries route demands bodies".split()


def run(root, fixtures, exe, rounds):
    assert len(os.sched_getaffinity(0)) == 1
    root.mkdir()
    columns = ["case", "mode", "trial", "wall", "ready", "render"] + outer + inner + scopes
    writer = csv.DictWriter(sys.stdout, columns + [s+"_calls" for s in scopes], lineterminator="\n")
    writer.writeheader()
    rng = random.Random(174)

    def sample(name, mode, k):
        d = root/name/mode
        d.mkdir(parents=True, exist_ok=True)
        cache = d/(f"empty-{k}" if mode == "cold" else "saved")
        cache.mkdir(mode=0o700, exist_ok=True)
        env = dict(os.environ, XDG_CACHE_HOME=str(cache), SOURCE_DATE_EPOCH="1800000000")
        for key in ("MIMALLOC_ALLOW_THP", "MIMALLOC_PURGE_DELAY", "YUAMI_CACHE", "YULANG_CACHE"):
            env.pop(key, None)
        if mode == "off":
            env.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        text = (fixtures/name/"article.yu").read_text()
        if k < 0:
            assert text.count("Notes on intervals") == 1
            text = text.replace("Notes on intervals", "Proof of intervals")
        article = d/"article.yu"
        article.write_text(text)
        stamp = 10**18
        os.utime(article, ns=(stamp, stamp))
        dest = d/"article.pdf"
        dest.unlink(missing_ok=True)
        start = monotonic_ns()
        p = subprocess.run([exe, "article.yu", "-o", dest.name], env=env, cwd=d,
                           timeout=90, capture_output=True)
        row = {"case": name, "mode": mode, "trial": k, "wall": monotonic_ns()-start}
        assert p.returncode == 0 and not p.stdout, (name, mode, p.stderr[-300:])
        saved = list(cache.rglob("*.yuc"))
        hit = (mode == "same" and k > 0) or (mode == "edit" and k >= 0)
        if mode == "off":
            assert not saved
        else:
            image, = saved
            assert (image.stat().st_mtime_ns == stamp) == hit
            os.utime(image, ns=(stamp, stamp))
        if k < 0:
            return
        assert dest.read_bytes() == (fixtures/name/"Main-default.pdf").read_bytes()
        for line in p.stderr.decode().splitlines():
            stage, key, ns, *calls = line.split()
            assert key not in row and stage in ("stage_ns", "scope_ns")
            row[key] = int(ns)
            if stage == "scope_ns":
                row[key+"_calls"] = int(calls[0])
        assert all(key in row for key in outer)
        assert all((key in row) != hit for key in inner+scopes)
        assert sum(row[key] for key in outer) <= row["wall"]
        row["ready"] = sum(row[key] for key in ("prelude", "restore", "compiled"))
        row["render"] = sum(row[key] for key in ("fonts", "execute", "pdf"))
        writer.writerow(row)
        sys.stdout.flush()

    jobs = [(case, mode) for case in cases for mode in modes]
    for case in cases:
        sample(case, "edit", -1)
    for k in range(rounds+1):
        rng.shuffle(jobs)
        for case, mode in jobs:
            sample(case, mode, k)


def show(path):
    with path.open() as f:
        data = [r for r in csv.DictReader(f) if int(r["trial"]) > 0]
    print("case mode n wall_ms min max ready_ms render_ms fonts_ms execute_ms pdf_ms ready_pct render_pct")
    for case in cases:
        for mode in modes:
            rows = [r for r in data if r["case"] == case and r["mode"] == mode]
            def ms(name, f=median):
                return round(f(int(r[name]) for r in rows)/1e6, 3)
            def pct(key):
                return round(median(100*int(r[key])/int(r["wall"]) for r in rows), 2)
            print(case, mode, len(rows), ms("wall"), ms("wall", min), ms("wall", max),
                  *(ms(k) for k in ("ready", "render", "fonts", "execute", "pdf")),
                  pct("ready"), pct("render"))
    print("scope case ms median_calls pct_ready")
    for case in cases:
        rows = [r for r in data if r["case"] == case and r["mode"] == "off"]
        for key in inner+scopes:
            print(key, case, ms(key), median(int(r[key+"_calls"]) for r in rows) if key in scopes else "-",
                  round(median(100*int(r[key])/int(r["ready"]) for r in rows), 2))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        show(Path(sys.argv[1]))
    else:
        run(*(Path(p).resolve() for p in sys.argv[1:4]), int(sys.argv[4]))
