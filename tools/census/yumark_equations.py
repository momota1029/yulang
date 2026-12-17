"""Check independent rows, authored tags, prose and links in both outputs."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader


def check(binary, math, mincho, gothic, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    src = directory / "test.yu"
    html = directory / "test.html"
    pdf = directory / "test.pdf"

    def render(body, web=False, every=False, error=None):
        template = header.replace("my number_all = false", "my number_all = true") if every else header
        src.write_text(template + marker + body)
        args = (["--html", src, html] if web else
                ["--flow", src, pdf, "𝑥𝑦𝑧𝑎𝑏+−=0123456789()", math, mincho, "--body", gothic])
        result = subprocess.run([binary, *args], capture_output=True, text=True, timeout=60)
        if error:
            assert result.returncode and error in result.stderr, (body, result.stderr)
            return
        assert not result.returncode, result.stderr
        if web:
            return html.read_text()
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return [(g.get("unicode"), float(g.get("x"))) for g in trace.findall(".//g")]

    sample = (examples / "yumark-equations.yum").read_text()
    marks = render(sample, every=True)
    text = "".join(c for c, _ in marks)
    assert all(text.count(tag) == 2 for tag in ("(A)", "(B)", "(1)", "(2)")), text
    assert "(3a)" in text and "(3b)" in text and "(4)" not in text
    links = PdfReader(pdf).pages[0]["/Annots"]
    ys = [a.get_object()["/Dest"][3] for a in links]
    assert len(ys) == 5 and all(a > b for a, b in zip(ys, ys[1:])), ys
    aligned = [x for c, x in marks if c == "="][2:5]
    assert len(aligned) == 3 and max(aligned) - min(aligned) < .01, aligned
    page = render(sample, web=True, every=True)
    assert page.index("(1)</span>") < page.index("class='intertext'") < page.index("(2)</span>")
    assert "(3b)</span>" in page and "(4)</span>" not in page
    for key in re.findall(r"href='#(p\d+)'", page):
        assert page.count(f"id='{key}'") == 1

    grouped = r"""$$:one
gather(x=y, x+x+x=y)
$$"""
    eq = [x for c, x in render(grouped) if c == "="]
    assert len(eq) == 2 and eq[1] > eq[0] + 5, eq
    page = render(grouped, web=True)
    assert "class='lhs'" not in page and page.count("(1)</span>") == 1
    # Keep every note with its equation even when several pairs cross pages.
    pair = r'\intertext("説明") \ x=y'
    long = "$$\n" + " \\\n".join(["a=b"] + [pair] * 20) + "\n$$"
    render(long)
    pages = PdfReader(pdf).pages
    assert len(pages) > 1
    for i, p in enumerate(pages):
        content = p.extract_text()
        assert content.count("=") == content.count("説明") + int(i == 0), content

    escaped = render(r'$$a=b \tag("A&B") \ \intertext("x < y & z") \ y=z$$', web=True)
    assert "(A&amp;B)" in escaped and "x &lt; y &amp; z" in escaped
    for body, error in [
        (r'$$x \notag \label("x")$$', "notag conflicts"),
        (r'$$x \tag("A") \tag("B")$$', "repeated tag"),
        ('$$::g\n' + r'x \notag$$', "row directive"),
        ('$$:g\n' + r'x \tag("X")$$', "row directive"),
        (r'$$x \ \intertext("end")$$', "between equation rows"),
        (r'$$x \intertext("text") \ y$$', "between equation rows"),
    ]:
        render(body, web=True, error=error)
    print("Gather, numbered groups, tags, intertext, page breaks and links OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
