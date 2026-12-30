"""Time the same whole-document edit on a fresh command line per sample."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from statistics import median
from time import monotonic_ns
import csv
import os
import random
import re
import resource
import subprocess
import sys
import unicodedata

here = Path(__file__).resolve().parent
pages = run_path(str(here.parent / "2026-12-30-typesetting-costs/pages.py"))
edit = {
    "section": ["# Methods", "= Methods", r"\section{Methods}"],
    "math": ["$$ x^2+y^2 $$", "$ x^2+y^2 $", r"\[x^2+y^2\]"],
    "text": ["New paragraph on subintervals."] * 3,
}


def article(case, i):
    start = (pages["ams"]["YUMARK"], pages["TYP"], pages["ams"]["TEX"])[i]
    rows = [f"Row {k:03d} is a short paragraph about intervals." for k in range(1, 164)]
    if case in edit:
        rows.insert(81, edit[case][i])
    elif case == "title":
        start = start.replace("Notes on intervals", "Notes on mappings")
    elif case == "heading":
        start = start.replace("Introduction", "Orientation")
    elif case == "many":
        rows[81:81] = [edit[k][i] for k in ("section", "math", "text", "math")]
    elif case == "remove":
        rows[77:93] = []
    elif case not in ("cold", "same", "off"):
        raise ValueError(case)
    return start + "\n\n".join(rows) + "\n\n" + ("\\end{document}\n" if i == 2 else "")


def verify(dest, case):
    text = subprocess.check_output(["pdftotext", "-raw", dest, "-"], timeout=15).decode()
    items = [int(s) for s in re.findall(r"Row\s+(\d+)\s+is a short paragraph about intervals\.", text)]
    expected = list(range(1, 164))
    if case == "remove":
        del expected[77:93]
    assert items == expected, (dest, case, len(items), text[:300])
    clean = re.sub(r"\s+", "", unicodedata.normalize("NFKC", text)).lower()
    for token, count in [("methods", int(case in ("section", "many"))),
                         ("x2+y2", 2 if case == "many" else int(case == "math")),
                         ("newparagraphonsubintervals.", int(case in ("many", "text"))),
                         ("orientation", int(case == "heading")),
                         ("notesonmappings", int(case == "title"))]:
        if token == "notesonmappings" and count and token in clean[:64]:
            continue  # The running title may repeat on later pages.
        if clean.count(token) != count:
            raise ValueError((dest, case, token, clean[:130], clean[3200:3450]))
    return text.count("\f"), sha256(dest.read_bytes()).hexdigest()


def execute(folder, command, env):
    dest = folder / "article.pdf"
    for ext in ["pdf", "aux", "log"]:
        (folder / ("article." + ext)).unlink(missing_ok=True)
    clock = resource.RUSAGE_CHILDREN
    u = resource.getrusage(clock)
    start = monotonic_ns()
    r = subprocess.run(command, cwd=folder, env=env, capture_output=True, timeout=180)
    wall = monotonic_ns() - start
    v = resource.getrusage(clock)
    cpu = round((v.ru_utime + v.ru_stime - u.ru_utime - u.ru_stime) * 1e9)
    if r.returncode or not dest.is_file():
        raise ValueError((command, r.stderr[:600], r.stdout[-600:]))
    return wall, cpu, dest


def run(root, binaries, rounds):
    assert len(os.sched_getaffinity(0)) == 1
    root.mkdir(mode=0o700)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("engine,case,trial,wall_ns,cpu_ns,pages,digest,unchanged_image".split(","))
    engines = ["before", "after", "Typst", "pdfLaTeX"]
    order = ["same", "math", "section", "text", "title", "heading", "many", "remove"]
    reference = {}
    rng = random.Random(204)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1800000000", OMP_NUM_THREADS="1",
               OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    for key in ("YUAMI_CACHE", "YULANG_CACHE"):
        env.pop(key, None)
    for k in range(rounds + 1):
        rng.shuffle(order)
        for name in engines[::1 if k % 2 else -1]:
            folder = root / name
            folder.mkdir(exist_ok=True)
            index = {"Typst": 1, "pdfLaTeX": 2}.get(name, 0)
            source = folder / ["article.yu", "article.typ", "article.tex"][index]
            if index == 0:
                cmd = [binaries[name], "article.yu", "-o", "article.pdf"]
                cache = folder / f"cache-{k}"
                cache.mkdir(mode=0o700)
                settings = dict(env, XDG_CACHE_HOME=str(cache))
                cases = ["off", "cold"] + order
            else:
                settings = env
                cmd = (["typst", "compile", "article.typ", "article.pdf"] if index == 1 else
                       ["pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "article.tex"])
                cases = order
            for case in cases:
                source.write_text(article(case, index))
                opts = dict(settings, YUAMI_CACHE="off", YULANG_CACHE="off") if case == "off" else settings
                wall, cpu, dest = execute(folder, cmd, opts)
                n, digest = verify(dest, case)
                hit = ""
                if index == 0:
                    if case == "cold":
                        image, = cache.rglob("*.yuc")
                        seed = image.read_bytes()
                    elif case != "off":
                        hit = int(image.read_bytes() == seed)
                        if not hit:
                            image.write_bytes(seed)
                    key = "same" if case in ("off", "cold") else case
                    if k == 0 and key not in reference:
                        if case != "off":
                            fresh = dict(settings, YUAMI_CACHE="off", YULANG_CACHE="off")
                            _, _, check = execute(folder, cmd, fresh)
                            reference[key] = verify(check, case)
                        else:
                            reference[key] = n, digest
                    if (n, digest) != reference[key]:
                        raise ValueError((name, case, digest, reference[key]))
                out.writerow([name, case, k, wall, cpu, n, digest, hit])
                sys.stdout.flush()


def report(path):
    rows = defaultdict(list)
    for row in csv.DictReader(path.open()):
        if int(row["trial"]):
            rows[row["case"], row["engine"]].append(row)
    print("case engine trials median_wall_ms min max median_cpu_ms reused")
    for (case, engine), group in sorted(rows.items()):
        wall = [int(r["wall_ns"]) / 1e6 for r in group]
        cpu = [int(r["cpu_ns"]) / 1e6 for r in group]
        hits = [r["unchanged_image"] for r in group if r["unchanged_image"]]
        print(case, engine, len(group), *(round(t, 3) for t in [median(wall), min(wall), max(wall), median(cpu)]),
              hits.count("1") if hits else "-")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        run(Path(sys.argv[1]).absolute(),
            dict(zip(["before", "after"], [str(Path(s).resolve()) for s in sys.argv[2:4]], strict=True)),
            int(sys.argv[4]))
