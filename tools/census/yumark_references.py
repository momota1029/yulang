"""Exercise authored statements, reference destinations and Japanese spacing in actual PDFs."""
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader


def check(binary, math, mincho, gothic, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    source = directory / "paper.yu"
    pdf = directory / "paper.pdf"

    def render(body, error=None, every=False):
        template = header.replace("my number_all = false", "my number_all = true") if every else header
        source.write_text(template + marker + body)
        previous = pdf.read_bytes() if error else None
        result = subprocess.run(
            [binary, "--flow", source, pdf, "𝑥𝑦𝑎𝑏𝑐+−=0123456789√()", math, mincho, "--body", gothic],
            capture_output=True, text=True, timeout=30,
        )
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            assert pdf.read_bytes() == previous
            return
        assert not result.returncode, result.stderr
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return [(g.get("unicode"), float(g.get("x")), float(g.get("y")))
                for g in trace.findall(".//g")]

    def near(actual, expected):
        assert abs(actual - expected) < 0.02, (actual, expected)

    def text(marks):
        return "".join(m[0] for m in marks)

    sample = render((examples / "yumark-references.yum").read_text())
    assert "補題1" in text(sample) and "定理2" in text(sample)
    assert len(PdfReader(pdf).pages[0]["/Annots"]) == 5
    body = r"""式\eqref("last")。

$$
a &= 1 \label("first") \
b &= 2 \
c &= 3 \label("last")
$$"""
    for every, number in [(False, 2), (True, 3)]:
        marks = render(body, every=every)
        assert text(marks).startswith(f"式({number})。")
        assert text(marks).count("(") == number + 1
        eq = [x for c, x, _ in marks if c == "="]
        assert len(eq) == 3 and max(eq)-min(eq) < 0.01
    short = render(r'$$x \label("one")$$')
    near(short[3][1] + 0.499*11/2, 419.53/2)
    shifted = render("$$"+"x "*52+r'\label("wide")$$')
    near(shifted[0][1], short[0][1])
    near(shifted[0][1] - (shifted[-2][1] + 0.499*11), 11)
    render("$$"+"x "*55+r'\label("wide")$$', "one em gap")

    # A reference in either direction points at the first line of the target.
    split = r"""\theorem(ref="first"){次は\theorem_ref("last")。}

\theorem{無名。}

\theorem(ref="last"){$$x=1$$

最初は\theorem_ref("first")。}"""
    marks = render(split)
    assert text(marks).startswith("定理1　次は定理3。定理2　無名。定理3𝑥")
    divided = split.replace(r'\theorem{無名。}', "無名。\n\n" + "文\n\n"*28)
    render(divided)
    pages = PdfReader(pdf).pages
    assert len(pages) == 2
    for i in (0, 1):
        [ref] = pages[i]["/Annots"]
        dest = ref.get_object()["/Dest"]
        assert dest[0].idnum == pages[1-i].indirect_reference.idnum and dest[1] == "/XYZ"
    render(split.replace('ref="last"', 'ref="first"'), "paragraphs 1 and 3")
    render(split.replace("theorem_ref", "eqref"), "expected equation")
    render(split.replace('ref="last"', 'ref="missing"'), "unknown label")
    render(r'\theorem(ref="key"){本文}' + '\n\n' + r'$$x \label("key")$$', "duplicate label")
    print("Author-defined headings, equation tags, two-way PDF links and diagnostics OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
