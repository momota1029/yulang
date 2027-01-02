"""Which checked control ranges went through selection grouping? Linux x86-64 only."""
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["version", "case", "steps", "passes", "prepared", "max_pass", "pdf_sha256"])
os.sched_setaffinity(0, {int(os.environ.get("CPU", "8"))})
os.environ.update(SOURCE_DATE_EPOCH="1800000000", YUMARK_FONTS=str(d / "fonts"))
for name in ("YUAMI_CACHE", "YULANG_CACHE", "YUAMI_STANDARD_HEADERS", "YUMARK_BODY_FONTS"):
    os.environ.pop(name, None)
for version in sys.argv[2:]:
    symbols = subprocess.check_output(["nm", "-C", d / version], text=True).splitlines()
    group = {s.split()[0]: s.split(" ", 2)[2] for s in symbols
             if " <yu_core::recursive::branch::Program>::group_selections::" in s}.values()
    assert group
    path = d / (version + "-spans.py")
    # Vec layout at Script::new and the two slice registers at group_selections
    # are checked against the size, alignment and non-overlap of each interval.
    path.write_text('''import gdb
gdb.execute("set disable-randomization off")
gdb.execute("set language c")

class Inspect(gdb.Breakpoint):
    def __init__(self, symbol, key, a, b):
        self.values = (key, a, b)
        super().__init__("'" + symbol + "'", internal=True)

    def stop(self):
        key, a, b = self.values
        print("observe", key, int(gdb.parse_and_eval(a)), int(gdb.parse_and_eval(b)))
        return False

Inspect("<yu_core::effect::nominal::syntax::script::Script>::new", "tape",
        "((unsigned long *)$rdx)[1]", "((unsigned long *)$rdx)[2]")
''' + "".join(f'Inspect({s!r}, "range", "$rsi", "$rdx")\n' for s in group) + 'gdb.execute("run")\n')
    for case in ("paper", "math"):
        root = d / f"spans-{version}-{case}"
        root.mkdir(mode=0o700)
        os.environ["XDG_CACHE_HOME"] = str(root)
        pdf = root / "article.pdf"
        log = subprocess.check_output([
            "gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off",
            "-x", path, "--args", d / version, "article.yu", "-o", pdf
        ], text=True, stderr=subprocess.STDOUT, cwd=d / "input" / case, timeout=40)
        (root / "log").write_text(log)
        assert "exited normally" in log and not list(root.rglob("*.yuc")), log[-800:]
        assert pdf.read_bytes() == (d / f"profile-before-{case}-0/article.pdf").read_bytes()
        seen = [s.split() for s in log.splitlines() if s.startswith("observe ")]
        (_, key, base, size), *calls = seen
        assert key == "tape" and calls
        n = int(size)
        covered = set()
        widths = []
        for _, key, ptr, length in calls:
            assert key == "range"
            first, offset = divmod(int(ptr) - int(base), 32)
            end = first + int(length)
            assert not offset and 0 <= first < end <= n, (first, end, n, offset)
            assert first % 64 == 0 and (end % 64 == 0 or end == n)
            assert covered.isdisjoint(range(first, end))
            covered.update(range(first, end))
            widths.append(end - first)
        assert (len(covered) == n) == (version == "before")
        out.writerow([version, case, n, len(calls), len(covered), max(widths),
                      sha256(pdf.read_bytes()).hexdigest()])
