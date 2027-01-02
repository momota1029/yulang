"""Compare math output and diagnostics. Run with the work directory and two CLI names."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

d, before, after = sys.argv[1:]
d = Path(d).resolve()
work = d / "transfers"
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
# In xearticle only the colon inside the set should become a relation.
xe = ("use std::mark::*\nuse std::mark::js::*\nuse std::mark::print::*",
      "xearticle(size=10, english=true, manuscript::get())")
def slides(font, classic):
    return ("use std::mark::*\nuse std::mark::beamer::*\nuse std::mark::beamer::theme::*\nuse std::mark::print::*",
            f'beamer(classic={classic}, size=11, font=slide_font({font}math="sansmath"), manuscript::get())')


letters = "<mi>A</mi><mi>V</mi><mi>f</mi><mi>f</mi><mi>i</mi><msup><mi>Y</mi><mn>2</mn></msup>"
op = "<mo form='prefix' movablelimits='false'>Ent</mo>"
binary = "<mrow class='bin'><mo>+</mo></mrow>"
frac = "<mfrac><mi>x</mi><mi>y</mi></mfrac>"
cases = [
    ("kern", ams,
     "<mi>d</mi><mi>Y</mi><mi>F</mi><mo>,</mo><mi>V</mi><mo>/</mo><mi>A</mi>"
     "<mrow class='sans'><mi>A</mi><mi>V</mi></mrow>", ""),
    ("dots", ams,
     "<mo class='dots'>⋯</mo><mo>∫</mo><mi>x</mi><mo class='dots'>⋯</mo><mo>,</mo>"
     "<mi>y</mi><mo class='dots'>…</mo>", ""),
    ("operators", ams,
     f"<mi>x</mi><mrow>{op}</mrow><mi>y</mi><mrow>{binary}</mrow><mi>z</mi>"
     f"<mrow><mi>a</mi>{op}</mrow>{binary}", ""),
    ("fences", ams,
     "<mrow class='paired'><mrow><mo>(</mo><mi>x</mi><mo>)</mo></mrow></mrow>"
     f"<mi>f</mi><mrow><mo>(</mo>{frac}<mo>)</mo></mrow>", ""),
    ("colon", xe,
     "<mi>f</mi><mo>:</mo><mrow><mo>{</mo><mi>x</mi><mo>:</mo><mi>y</mi><mo>}</mo></mrow>", ""),
    ("stock", slides("", "true"), letters, ""),
    ("ja-latin", slides('family="ja-latin",', "false"), letters, ""),
    ("bad-pair", ams, "<mrow class='paired'><mi>a</mi><mi>b</mi></mrow>",
     "expected one fenced expression"),
]

for name, (imports, render), xml, message in cases:
    text = source % (imports, xml, render)
    if render.startswith("beamer"):
        text = text.replace("$$ ", "\\frame[Text]:\n    $$ ", 1)
    (work / "main.yu").write_text(text, encoding="utf-8")
    outputs = []
    for cli in (before, after):
        pdf = work / "sample.pdf"
        pdf.unlink(missing_ok=True)
        result = subprocess.run([d / cli, "main.yu", "-o", pdf.name], cwd=work,
                                capture_output=True, timeout=60)
        assert not result.stdout and result.stderr.strip() == message.encode(), (name, cli, result)
        assert result.returncode == int(bool(message)) and pdf.is_file() == (not message), (name, cli)
        outputs.append(result.stderr if message else pdf.read_bytes())
    assert outputs[0] == outputs[1] and (message or outputs[0].startswith(b"%PDF")), name
    print(name, message or sha256(outputs[0]).hexdigest(), sep="\t", flush=True)
