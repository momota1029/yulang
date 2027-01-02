"""Exercise the merged math branches, checking files and exact error text."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
versions = sys.argv[2:]
work = d / "frames"
work.mkdir(exist_ok=True)
os.environ.update(YUAMI_CACHE="off", YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
for name in ("YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(name, None)
head = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::*

my sample = math {mathml:"%s",}
write_article manuscript::get()

...

$$ \sample; $$
"""
row = "<mtr><mtd><mi>a</mi></mtd></mtr>"
wide = "<mtr><mtd><mi>b</mi></mtd><mtd><mi>c</mi></mtd></mtr>"
cases = [
    ("script", "<msub><msup><mi>x</mi><mn>2</mn></msup><mi>i</mi></msub>", ""),
    ("cases", "<mrow><mo>{</mo><mtable columnalign='left'>" + row + row + "</mtable></mrow>", ""),
    ("table", "<mrow><mo>(</mo><mtable>" + wide + wide + "</mtable><mo>)</mo></mrow>", ""),
    ("bar", "<mrow><mi>f</mi><mo stretchy='true'>|</mo></mrow>", ""),
    ("empty", "<mrow><mtable><mtr><mtd></mtd></mtr></mtable></mrow>", "empty mtd"),
    ("unequal", "<mrow><mtable>" + row + wide + "</mtable></mrow>", "unequal matrix row lengths"),
    ("bad-script", "<msub><mi>x</mi><mi>i</mi><mi>j</mi></msub>", "too many children in msub"),
]

for name, xml, message in cases:
    (work / "main.yu").write_text(head % xml)
    first = None
    for version in versions:
        pdf = work / f"{version}.pdf"
        pdf.unlink(missing_ok=True)
        result = subprocess.run([d / version, "main.yu", "-o", pdf.name], cwd=work,
                                capture_output=True, timeout=60)
        assert not result.stdout and result.stderr.decode().strip() == message, (name, version, result)
        assert result.returncode == int(bool(message)) and pdf.is_file() == (not message), (name, version)
        data = result.stderr if message else pdf.read_bytes()
        if first is None:
            first = data
        assert data == first
    print(name, message or sha256(first).hexdigest(), sep="\t")
