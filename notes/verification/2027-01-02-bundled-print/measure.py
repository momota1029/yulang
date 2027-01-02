"""Run fresh CLI processes. The optional debugger runs are never timed."""
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
from runpy import run_path
import subprocess
import sys
from time import monotonic_ns

d = Path(sys.argv[1]).resolve()
mode, tag = sys.argv[2:]
assert mode in ("time", "calls")
cpu = int(os.environ.get("CPU", "10"))
os.sched_setaffinity(0, {cpu})
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"))
for key in ("YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
pages = run_path(str(Path("notes/verification/2026-12-30-typesetting-costs/pages.py").resolve()))
base = d / (mode + "-" + tag)
base.mkdir(mode=0o700)
pages["sources"](base)
observed = {}
targets = {
    "link": "<yu_core::effect::nominal::syntax::modules::Link>::collect",
    "compile": "<yu_core::effect::nominal::syntax::prelude::Prelude>::compile_body",
    "decode": "yu_core::effect::nominal::syntax::script::cache::print::decode",
    "bind": "<yu_core::effect::nominal::syntax::script::document::print::Window>::bind",
}


def debugger():
    path = base / "count.gdb"
    with path.open("w") as f:
        print("set disable-randomization off\nset language c", file=f)
        for key, name in targets.items():
            print(f"break '{name}'\ncommands\nsilent\nprintf \"phase {key}\\n\"\ncontinue\nend", file=f)
        print("run", file=f)
    return ["gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off", "-x", path, "--args"]


prefix = debugger() if mode == "calls" else []
rows = csv.writer(sys.stdout, lineterminator="\n")
metrics = list(targets) if prefix else ["wall_ns", "cpu_ns", "rss_kib"]
rows.writerow(["case", "header", "version", "trial", "cpu", *metrics, "pages", "cache_bytes", "pdf_sha256"])


def sample(case, header, version, trial):
    cwd = base / case
    store = cwd / f"{header}-{version}-{trial}"
    store.mkdir(mode=0o700)
    os.environ["XDG_CACHE_HOME"] = str(store)
    dest = cwd / "article.pdf"
    dest.unlink(missing_ok=True)
    other = version in ("typst", "pdflatex")
    if version == "typst":
        cmd = ["typst", "compile", "article.typ", "article.pdf"]
    elif version == "pdflatex":
        for suffix in ("aux", "log"):
            (cwd / f"article.{suffix}").unlink(missing_ok=True)
        cmd = ["pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", "article.tex"]
    else:
        cmd = prefix + [d / version, "article.yu", "-o", "article.pdf"]
    log = store / "output"
    with log.open("wb") as f:
        start = monotonic_ns()
        with subprocess.Popen(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            elapsed = monotonic_ns() - start
            proc.returncode = os.waitstatus_to_exitcode(status)
    output = log.read_text()
    assert proc.returncode == 0 and dest.is_file(), (cmd, output)
    if prefix:
        assert output.count("Breakpoint ") == len(targets) and "exited normally" in output, output
        phases = re.findall(r"^phase (\w+)$", output, re.MULTILINE)
        values = [phases.count(k) for k in targets]
    else:
        assert other or not output, output
        values = [elapsed, round(1e9 * (usage.ru_utime + usage.ru_stime)), usage.ru_maxrss]
    private = version == "plain" or (version == "before" and header == "spaced")
    images = list(store.rglob("*.yuc"))
    assert len(images) == int(private), (case, header, version, images)
    data = dest.read_bytes()
    if not other:
        assert observed.setdefault(case, data) == data
    count, _ = pages["read_pages"](dest, pages["CASES"][case])
    size = images[0].stat().st_size if images else 0
    rows.writerow([case, header, version, trial, cpu, *values, count, size, sha256(data).hexdigest()])
    sys.stdout.flush()


if tag == "repeat":
    for trial in range(6):
        for case in ["paper", "math"]:
            for version in ["before", "after", "typst"][::1 if trial % 2 == 0 else -1]:
                sample(case, "original", version, trial)
    sys.exit(0)

for case in ["paper", "math"]:
    path = base / case / "article.yu"
    article = path.read_text()
    assert article.count("\nwrite_article ") == 1
    for header in ["original", "spaced"]:
        path.write_text(article if header == "original" else article.replace("\nwrite_article ", "\n\nwrite_article "))
        for trial in range(1 if prefix else 4):
            versions = ["before", "after"]
            if header == "original" and tag == "primary":
                versions += ["plain", "typst", "pdflatex"]
            elif header == "original" and tag == "secondary":
                versions.append("typst")
            if prefix:
                versions = [tag]
            for version in versions[::1 if trial % 2 == 0 else -1]:
                sample(case, header, version, trial)
