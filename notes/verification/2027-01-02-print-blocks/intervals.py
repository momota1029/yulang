"""Break on the unmodified CLI. Measure only scheduled time on the decoder thread."""
import csv
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
pages = run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")
cpu = int(os.environ.get("CPU", "8"))
os.sched_setaffinity(0, {cpu})
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"))
for key in ("PRINT_RSS", "YUAMI_CACHE", "YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
root = d / "boundaries"
root.mkdir(mode=0o700)
pages["sources"](root)
stamps = ["start-decode", "start-link", "end-link", "start-prepare", "end-prepare",
          "end-decode", "start-vm", "end-vm"]
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow(["case", "version", "trial", "cpu",
               "load_ns", "link_ns", "check_ns", "prepare_ns", "total_ns",
               "validation_ns", "execute_ns",
               "steps", "step_capacity", "events", "event_capacity", "pdf_sha256"])
hashes = {}


def breakpoints(version):
    # Keep the previous phase boundaries. Follow the renamed linker
    # and Script::execute, which encloses run_session even if inlined.
    path = here.parent / "2027-01-02-print-inflate" / "boundaries.py"
    text = path.read_text()
    # Rust may inline the inflater. Keep only the common outer boundaries.
    text = text[:text.index("# The last vector")] + text[text.index('Measure("link"'):]
    text = text[:text.index('Measure("inflate"')] + text[text.index('gdb.execute("run")'):]
    text = text.replace("::Image>::link", "::Image>::link_with_types")
    symbols = subprocess.check_output(["nm", "-C", d / version], text=True)
    vm, = [line.split(" ", 2)[2] for line in symbols.splitlines()
           if " <yu_core::effect::nominal::syntax::script::Script>::execute::<std::io::stdio::StdoutLock, " in line
           and ">::run_with_print_inputs<std::io::stdio::StdoutLock," in line]
    dest = root / (version + ".py")
    dest.write_text(text.replace('gdb.execute("run")',
                                 f'Measure("vm", {vm!r})\ngdb.execute("run")'))
    return dest


scripts = {version: breakpoints(version) for version in ("before", "after")}


def measure(case, version, trial):
    cwd = root / case
    store = cwd / f"{version}-{trial}"
    store.mkdir(mode=0o700)
    os.environ["XDG_CACHE_HOME"] = str(store)
    pdf = cwd / "article.pdf"
    pdf.unlink(missing_ok=True)
    command = ["gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off",
               "-x", scripts[version], "--args", d / version, "article.yu", "-o", pdf]
    proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, cwd=cwd, timeout=20)
    log = proc.stdout
    (store / "output").write_text(log)
    assert proc.returncode == 0 and "exited normally" in log and pdf.is_file(), log
    points = [line.split() for line in log.splitlines() if line.startswith("track ")]
    assert [p[1] for p in points] == stamps and len({p[2] for p in points}) == 1, log
    (steps, step_cap), (events, event_cap) = [
        list(map(int, line.split()[1:])) for line in log.splitlines() if line.startswith("column ")]
    assert 0 < events <= event_cap and 0 < steps <= step_cap
    ns = [int(p[3]) for p in points]
    assert ns == sorted(ns) and not list(store.rglob("*.yuc"))
    digest = sha256(pdf.read_bytes()).hexdigest()
    assert hashes.setdefault(case, digest) == digest
    pages["read_pages"](pdf, pages["CASES"][case])
    rows.writerow([case, version, trial, cpu, ns[1]-ns[0], ns[2]-ns[1], ns[3]-ns[2],
                   ns[4]-ns[3], ns[5]-ns[0], ns[3]-ns[1], ns[7]-ns[6],
                   steps, step_cap, events, event_cap, digest])
    sys.stdout.flush()


for trial in range(4):
    for case in ("paper", "math"):
        for version in ["before", "after"][::1 if trial % 2 == 0 else -1]:
            measure(case, version, trial)
