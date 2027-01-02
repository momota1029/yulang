"""Compare math frame reductions with two CLI builds and fixed fonts."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

directory, before, after = sys.argv[1:]
d = Path(directory).resolve()
work = d / "reduction"
work.mkdir(exist_ok=True)
os.environ.update(YUAMI_CACHE="off", YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
for key in ("YUAMI_STANDARD_HEADERS", "YULANG_CACHE", "YUMARK_BODY_FONTS"):
    os.environ.pop(key, None)

source = r"""use std::mark::format::*
use std::mark::typeset::*
%s

my sample = math {mathml:"<mrow>%s</mrow>",}
%s

...

$$ \sample; $$
"""
ams = ("use std::mark::ams::*", "write_article manuscript::get()")
js = ("use std::mark::*\nuse std::mark::js::*\nuse std::mark::print::*",
      "jsarticle(size=11, manuscript::get())")
base = "<mi>x</mi><mi>i</mi><mn>2</mn>"
cases = [
    ("row", ams,
     "<mi>f</mi><mo lspace='0.111111em' rspace='0.333333em'>:</mo><mi>x</mi><mo>=</mo>"
     "<mrow><mo>[</mo><mfrac linethickness='0'><mi>n</mi><mi>k</mi></mfrac><mo>]</mo></mrow>", ""),
    # The script changes the spacing on its right, leaving the left edge intact.
    ("japanese", js, None, ""),
    ("nuclei", ams,
     "<mi>a</mi><msub><mo>+</mo><mi>k</mi></msub><mi>b</mi><mo>=</mo>"
     "<msubsup><mo>∫</mo><mn>0</mn><mn>1</mn></msubsup><mi>x</mi>", ""),
    ("notes", ams,
     "<mover accent='false'><mover accent='true'><mi>x</mi>"
     "<mo class='brace' stretchy='true'>⏞</mo></mover><mi>n</mi></mover>"
     "<munder accentunder='false'><mover accent='false'><mo stretchy='true'>→</mo>"
     "<mi>u</mi></mover><mi>v</mi></munder><mi>y</mi>", ""),
    ("inference", ams,
     "<mrow class='infer'><mfrac><mrow><mi>P</mi></mrow><mrow><mi>Q</mi></mrow></mfrac>"
     "<mtext>R</mtext></mrow>", ""),
    # Empty groups and highlights own their errors. An empty script
    # must still report the ordinary empty-element diagnostic.
    ("highlight", ams, "<mpadded data-yu='1 0 0 0 240 240 0 0'><mi>x</mi></mpadded>", ""),
    ("empty-highlight", ams, "<mpadded data-yu='1 0 0 0 240 240 0 0'></mpadded>",
     "expected one highlight child"),
    ("empty-rule", ams, "<mrow class='infer'></mrow>", "expected an inference conclusion"),
    ("empty-script", ams, "<msub></msub>", "empty msub"),
    # A table inside a rule has to pass rule validation first.
    ("table-label", ams,
     "<mrow class='infer'><mi>P</mi><mtable><mtr><mtd><mi>x</mi></mtd></mtr></mtable></mrow>",
     "expected a rule name"),
    # Reject a non-label before finishing the incomplete script.
    ("label-first", ams,
     "<mrow class='infer'><mi>P</mi><msubsup><mi>x</mi><mi>i</mi></msubsup></mrow>",
     "expected a rule name"),
    # For an ordinary parent, finish the fourth child before checking capacity.
    ("child-first", ams, f"<msubsup>{base}<mfrac><mi>n</mi></mfrac></msubsup>",
     "missing child in mfrac"),
    ("fourth", ams, f"<msubsup>{base}<mi>y</mi></msubsup>", "too many children in msubsup"),
]

for name, (imports, render), xml, error in cases:
    if xml is None:
        # Use a source formula so the frontend measures the text runs.
        article = imports + "\n" + render + '\n\n...\n\n$$ "甲" x_i "乙" y^2 "丙" x_i^2 "丁" $$\n'
    else:
        article = source % (imports, xml, render)
    (work / "main.yu").write_text(article, encoding="utf-8")
    outputs = []
    for cli in (before, after):
        pdf = work / "sample.pdf"
        pdf.unlink(missing_ok=True)
        r = subprocess.run([d / cli, "main.yu", "-o", pdf.name], cwd=work,
                           capture_output=True, timeout=90)
        assert not r.stdout and r.stderr.strip() == error.encode(), (name, cli, r)
        assert r.returncode == int(bool(error)) and pdf.is_file() == (not error), (name, cli, r)
        outputs.append(r.stderr if error else pdf.read_bytes())
    assert outputs[0] == outputs[1] and (error or outputs[0].startswith(b"%PDF")), name
    print(name, error or sha256(outputs[0]).hexdigest(), sep="\t", flush=True)
