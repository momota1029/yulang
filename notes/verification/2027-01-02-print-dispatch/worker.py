"""Select the bundled writer for print and the usual evaluation route otherwise."""
from pathlib import Path
import sys

base = Path(sys.argv[1]) / "notes/verification/2027-01-01-vm-literals"


def edit(name, old, new):
    path = base / name
    text = path.read_text()
    assert text.count(old) == 1
    path.write_text(text.replace(old, new))


edit("worker.rs", "print, true).unwrap();", "print, !print).unwrap().for_print();")
edit("bench.py", "            p = stack.enter_context", """
            if name in ("paper", "math"):
                os.environ.pop("YULANG_CACHE", None)
                os.environ.pop("YUAMI_CACHE", None)
                cache = d / f"empty-{name}-{version}"
                cache.mkdir(mode=0o700, exist_ok=True)
                os.environ["XDG_CACHE_HOME"] = str(cache)
            else:
                os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            p = stack.enter_context""")
edit("bench.py", "    assert all(p.returncode == 0 for p in workers.values())", """
    assert all(p.returncode == 0 for p in workers.values())
    assert not any(d.glob("empty-*/**/*.yuc"))""")
