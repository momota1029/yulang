"""Compare complete files, including drawing IDs, before/after wide accent measurement."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
work = d / "accents"
work.mkdir(exist_ok=True)
os.environ.update(YUAMI_CACHE="off", YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
for key in ("YUAMI_STANDARD_HEADERS", "YULANG_CACHE", "YUMARK_BODY_FONTS"):
    os.environ.pop(key, None)
base = """use std::mark::format::*
use std::mark::typeset::*
"""
js = base + """use std::mark::*
use std::mark::js::*
use std::mark::print::*
jsarticle(size=11, manuscript::get())
...
"""
ams = base + """use std::mark::ams::*
write_article manuscript::get()
...
"""
# Two em, nested measurements, distinct cursors and an unmeasured closing formula.
groups = ["widehat(a L O) quad widetilde(h p K)", "widehat(A Q U) quad widetilde(a c q)",
          "widehat(widetilde(x + y))", "sum_(substack(k in widehat(A(n)); k(-1)=-I))x_k",
          "sum_(substack(k in widetilde(M(n)); k(-1)=-I))x_k"]
body = "\n".join("\n$$ " + s + " $$\n" for s in ["x^2", *groups, groups[0], "sqrt(x^2+y^2)"])
for label, source in [("js", js + body),
                      ("js-cm", js.replace("size=11,", "size=11, amsfonts=false,") + body),
                      ("ams", ams + body), ("inline", ams + "\nStart $ widehat(A(n)) $ and $ x $ again $ widehat(A(n)) $.\n")]:
    (work / "main.yu").write_text(source)
    files = []
    for version in sys.argv[2:]:
        path = work / f"{version}-{label}.pdf"
        path.unlink(missing_ok=True)
        subprocess.run([d / version, "main.yu", "-o", path.name], cwd=work, check=True, timeout=100)
        files.append(path.read_bytes())
    assert files and files[0].startswith(b"%PDF") and all(b == files[0] for b in files)
    print(label, sha256(files[0]).hexdigest(), sep="\t", flush=True)
