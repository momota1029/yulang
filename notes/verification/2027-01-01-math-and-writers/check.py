"""Regressions for the shared finish and token paths. Use real CLI output."""
import os
from pathlib import Path
import subprocess
import sys
from hashlib import sha256

d = Path(sys.argv[1]).resolve()
work = d / "cases"
work.mkdir(exist_ok=True)
os.environ.update(YUAMI_CACHE="off", YUMARK_FONTS=str(d/"fonts"), SOURCE_DATE_EPOCH="1800000000")
os.environ.pop("YULANG_CACHE", None)
head = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::*

my sample = math {mathml:"%s",}
write_article manuscript::get()

...

$$ \\sample; $$
"""
rule = "<mrow class='infer'><mi>P</mi>%s</mrow>"
bmod = "<mo lspace='0.277778em' rspace='0.277778em'>%s</mo>"
prefix = "<mo form='prefix' movablelimits='true'>%s</mo>"
fixed = "<mo minsize='1.8em' maxsize='1.8em'>%s</mo>"
tests = [
    ("mod", "<mrow><mi>x</mi>"+(bmod % "mod")+"<mn>2</mn></mrow>", ""),
    ("ops", "<mrow>"+(prefix % "max")+"<mi>x</mi>"+(prefix % "lim sup")+"<mi>y</mi></mrow>", ""),
    ("fences", "<mrow>"+(fixed % "(")+"<mi>x</mi>"+(fixed % ")")+"</mrow>", ""),
    ("rule", rule % "<mtext>R</mtext>", ""),
    ("infix", bmod % "add", "expected the binary modulus"),
    ("matrix", rule % "<mtable></mtable>", "expected a rule name"),
    ("extra", rule % "<mtext>R</mtext><mtext>Q</mtext>", "expected a rule name"),
    ("accent", "<mover accent='true'><mi>x</mi><mi>q</mi></mover>", "unsupported math accent"),
]
for name, xml, message in tests:
    (work / "main.yu").write_text(head % xml)
    first = None
    for version in ["before", "after"]:
        pdf = work / "out.pdf"
        pdf.unlink(missing_ok=True)
        r = subprocess.run([d/("yuami-"+version), "main.yu", "-o", pdf.name], cwd=work,
                           capture_output=True, timeout=65)
        assert not r.stdout and r.stderr.decode().strip() == message, (name, version, r)
        assert r.returncode == bool(message) and pdf.is_file() == (not message), (name, version, r)
        data = pdf.read_bytes() if not message else r.stderr
        if first is None:
            first = data
        assert data == first
    print(name, message or sha256(first).hexdigest(), sep="\t")
