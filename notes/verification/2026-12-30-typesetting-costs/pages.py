"""Typeset the same numbered paragraphs with the installed command line tools."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import random
import re
import resource
from runpy import run_path
import statistics
import subprocess
import sys
import unicodedata
from time import monotonic_ns

D = Path(__file__).resolve().parent
ams = run_path(str(D.parents[2] / "tools/check-yumark-ams-pagination.py"))
TYP = """#set page("us-letter", margin: (x: 1.75in, y: 1.25in), numbering: "1")
#set text(font: "Latin Modern Roman", size: 10pt)
#set par(leading: 5pt, spacing: 6.2pt, first-line-indent: 10pt)
#set heading(numbering: "1.")
#align(center)[
  *Notes on intervals*

  Temi Narita
]

*Abstract.* We describe a map between two intervals.

= Introduction

"""
CASES = {"short": 2, "paper": 163, "long": 1000, "math": 32}


def sources(root):
    for name, n in CASES.items():
        path = root / name
        path.mkdir(exist_ok=True, parents=True)
        tex, yu, typ = ams["TEX"], ams["YUMARK"], TYP
        for i in range(1, n+1):
            row = f"Row {i:03d} is a short paragraph about intervals.\n\n"
            tex += row
            yu += row
            typ += row
            if name == "math":
                formula = f"f(x) = frac(x^2 + {i}, 1+x^2) + sqrt(x^2+y^2)"
                tex += rf"\[f(x) = \frac{{x^2 + {i}}}{{1+x^2}} + \sqrt{{x^2+y^2}}\]" + "\n\n"
                yu += f"$$ {formula} $$\n\n"
                typ += f"$ {formula} $\n\n"
        (path/"article.tex").write_text(tex + "\\end{document}\n")
        (path/"article.yu").write_text(yu)
        (path/"article.typ").write_text(typ)


def read_pages(pdf, n):
    text = subprocess.check_output(["pdftotext", "-raw", pdf, "-"], timeout=15).decode()
    labels = re.findall(r"Row\s+(\d+)\s+is a short paragraph about intervals\.", text)
    if list(map(int, labels)) != list(range(1, n+1)):
        raise ValueError((pdf, len(labels), n, text[:300]))
    if pdf.parent.name == "math":
        clean = re.sub(r"\s+", "", unicodedata.normalize("NFKC",text))
        # Poppler extracts the radical in the TeX font as a small p.
        constants = re.findall(r"f\(x\)=x2\+(\d+)1\+x2\+[√p]x2\+y2", clean)
        if list(map(int,constants)) != list(range(1,n+1)):
            raise ValueError((pdf, "formula sequence",constants))
    pages = text.rstrip("\n").split("\f")
    if pages[-1] == "":
        pages.pop()
    return len(pages), "/".join(str(p.count("Row ")) for p in pages)


def sample(root, name, engine, mode, program, k, results):
    folder = root / name
    dest = folder/"article.pdf"
    dest.unlink(missing_ok=True)
    env = os.environ.copy()
    for key in ("YULANG_CACHE", "YUAMI_CACHE"):
        env.pop(key, None)
    if engine == "Typst":
        cmd = ["typst", "compile", "article.typ", dest]
    elif engine == "pdfLaTeX":
        cmd = ["pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "article.tex"]
        for suffix in ("aux", "log"):
            (folder / f"article.{suffix}").unlink(missing_ok=True)
    else:
        if "XDG_CACHE_HOME" in env:
            cache = Path(env["XDG_CACHE_HOME"]) / engine
            cache.mkdir(mode=0o700, parents=True, exist_ok=True)
            env["XDG_CACHE_HOME"] = str(cache)
        if mode == "off":
            env.update(YULANG_CACHE="off", YUAMI_CACHE="off")
        cmd = [program, "article.yu", "-o", dest]
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = monotonic_ns()
    proc = subprocess.run(cmd, capture_output=True, env=env, cwd=folder, timeout=150)
    wall = monotonic_ns() - start
    end = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = round((end.ru_utime + end.ru_stime - usage.ru_utime - usage.ru_stime)*1e9)
    if proc.returncode or not dest.is_file():
        sys.stderr.buffer.write(proc.stdout[-1300:]+proc.stderr[:1600])
        raise RuntimeError((name, engine, k, proc.returncode))
    if proc.stderr and k == 0:
        sys.stderr.buffer.write(proc.stderr[:400])
    digest = sha256(dest.read_bytes()).hexdigest()
    pages, counts = read_pages(dest, CASES[name])
    if engine not in ("Typst", "pdfLaTeX") and digest != results.setdefault(name, digest):
        raise ValueError((name, engine, "changed PDF", digest, results[name]))
    if k == 0:
        dest.replace(folder / f"{engine}-{mode}.pdf")
    return name, k, engine, mode, wall, cpu, pages, counts, digest


def bench(args):
    if len(os.sched_getaffinity(0)) != 1:
        raise ValueError("choose one logical CPU")
    root = args.work.resolve()
    sources(root)
    jobs = [("Typst", "default", None), ("pdfLaTeX", "default", None)] if not args.pair else []
    for label, prog in args.engine:
        path = Path(prog).resolve(strict=True)
        jobs.append((label, "default", path))
        if not args.pair:
            jobs.append((label, "off", path))
    rng = random.Random(124721)
    results = {}
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "trial", "engine", "cache", "wall_ns", "cpu_ns", "pages", "paragraphs", "sha256"])
    cases = list(CASES)
    for k in range(args.rounds+1):
        rng.shuffle(cases)
        for name in cases:
            order = jobs[:]
            if args.pair:
                if k % 2 == 0:
                    order.reverse()
            else:
                rng.shuffle(order)
            for engine, mode, program in order:
                out.writerow(sample(root, name, engine, mode, program, k, results))
                sys.stdout.flush()


def summary(path):
    groups = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            if int(row["trial"]):
                key = (row["case"], row["engine"], row["cache"])
                groups.setdefault(key, []).append(row)
    for key, rows in sorted(groups.items()):
        def t(v):
            return round(statistics.median(int(row[v+"_ns"]) for row in rows)/1e6, 3)
        print(*key, len(rows), t("wall"), t("cpu"), rows[0]["pages"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--engine", action="append", nargs=2)
    parser.add_argument("--pair", action="store_true")
    parser.add_argument("--rounds", type=int, default=12)
    options = parser.parse_args()
    if options.engine:
        bench(options)
    else:
        summary(options.work)
