"""Inspect formula notes, subequation tags, placements and actual link destinations."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader


def check(binary, modern, asana, stix, mincho, gothic, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    sample = (examples / "yumark-annotations.yum").read_text()
    src = directory / "sample.yu"
    html = directory / "sample.html"
    pdf = directory / "sample.pdf"
    symbols = "𝑥𝑦𝑎𝑏𝑐𝑑𝑒𝑓𝑔𝑖𝑛𝑡𝑢𝑣𝑤𝑧+−=0123456789≤≥<>√()[]{}|‖"

    def render(body, font=modern, web=False, error=None):
        src.write_text(header + marker + body)
        args = (["--html", src, html] if web else
                ["--flow", src, pdf, symbols, font, mincho, "--body", gothic])
        result = subprocess.run([binary, *args], capture_output=True, text=True, timeout=60)
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            return
        assert not result.returncode, result.stderr
        if web:
            return html.read_text()
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return [(g.get("unicode"), float(g.get("x")), float(g.get("y")),
                 float(span.get("trm").split()[0]), span.get("font").split("+")[-1])
                for span in trace.findall(".//span") for g in span.findall("g")]

    for font in (modern, asana, stix):
        marks = render(sample, font)
        text = "".join(g[0] for g in marks)
        for symbol in "⏞⏟→←":
            assert text.count(symbol) == 1, (font, text)
        assert "式(1)" in text and "式(1b)" in text and "式(2)" in text
        assert "(1a)" in text and "(1b)" in text
        # The six-term brace exceeds the prepared variants. Its annotation
        # is smaller than the nucleus and centered within its extent.
        base = next(g for g in marks if g[0] == "𝑎")
        note = next(g for g in marks if g[0] == "測" and g[3] < 10)
        end = next(g for g in marks if g[0] == "𝑓")
        assert base[1] < note[1] < end[1] and base[2] < note[2]
        assert note[4] == "IPAexMincho"
        arrow = next(g for g in marks if g[0] == "←")
        upper = next(g for g in marks if g[0] == "𝑔")
        lower = next(g for g in marks if g[0] == "右" and g[3] < 10)
        assert upper[2] < arrow[2] < lower[2] and upper[1] > lower[1]
        # The same movable operator appears once inline and once on display.
        ops = [g for i, g in enumerate(marks) if text.startswith("arg min", i)]
        scripts = [g for g in marks if g[0] == "𝑡" and g[3] < 10]
        assert len(ops) == len(scripts) == 2, (ops, scripts, text)
        assert scripts[0][1] > ops[0][1] + 30
        assert ops[1][1] < scripts[1][1] < ops[1][1] + 30
        assert all(script[2] > op[2] for op, script in zip(ops, scripts))
        links = PdfReader(pdf).pages[0]["/Annots"]
        destinations = [a.get_object()["/Dest"][3] for a in links]
        assert len(destinations) == 3 and destinations[0] > destinations[1] > destinations[2]

    page = render(sample, web=True)
    assert "movablelimits='true'>arg min</mo>" in page
    assert page.count("class='brace'") == 2
    targets = re.findall(r"href='#(p\d+)'", page)
    assert len(set(targets)) == 3
    assert all(page.count(f"id='{key}'") == 1 for key in targets)
    assert f"<div class='equations' id='{targets[0]}'>" in page
    assert page.index("(1a)</span>") < page.index("(1b)</span>") < page.index("(2)</span>")

    body = r"\ref:parent;から\ref:last;まで。" + "\n\n$$::parent\n"
    body += "x = y \\\n" * 26 + 'y = x \\label("last")\n$$'
    marks = render(body)
    text = "".join(g[0] for g in marks)
    assert "(1z)" in text and text.count("(1aa)") == 2
    reader = PdfReader(pdf)
    assert len(reader.pages) > 1
    first, last = reader.pages[0]["/Annots"]
    for link, target in [(first, reader.pages[0]), (last, reader.pages[-1])]:
        assert link.get_object()["/Dest"][0].idnum == target.indirect_reference.idnum
    # Even an anonymous group numbers each unlabeled row. The next
    # labeled equation advances the parent counter exactly once.
    anonymous = r"""$$::
underbrace(x) = y \
limits("max")^n_i x = y
$$

$$op("r<&>")_i = y \label("next")$$"""
    text = "".join(g[0] for g in render(anonymous))
    assert "r<&>" in text and text.index("(1a)") < text.index("(1b)") < text.index("(2)")
    page = render(anonymous, web=True)
    assert "r&lt;&amp;&gt;" in page and "(1b)</span>" in page and "(2)</span>" in page

    duplicate = '$$::dup\nx = y \\label("dup")\n$$'
    for web in (True, False):
        render(duplicate, web=web, error="duplicate label")
    print("Annotations in three math faces, movable limits, HTML, PDF and 27 subequations OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
