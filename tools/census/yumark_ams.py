"""Check the two projections of the same formulas with Latin Modern Math and IPAex."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET


def check(binary, math, mincho, gothic, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    src = directory / "paper.yu"
    html = directory / "paper.html"
    pdf = directory / "paper.pdf"
    symbols = "𝑥𝑦𝑎𝑏𝑐𝑑𝑒𝑓+−=0123456789≤≥<>√()[]{}|‖"

    def render(body, error=None):
        src.write_text(header + marker + body)
        result = subprocess.run(
            [binary, "--map", "--flow", src, pdf, symbols, math, mincho, "--body", gothic],
            capture_output=True, text=True, timeout=40,
        )
        if error:
            assert result.returncode and error in result.stderr, result.stderr
            return
        assert not result.returncode, result.stderr
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return json.loads(result.stdout)["entries"], [
            (g.get("unicode"), float(g.get("x")), float(g.get("y")),
             float(span.get("trm").split()[0]), span.get("font").split("+")[-1])
            for span in trace.findall(".//span") for g in span.findall("g")
        ]

    entries, marks = render((examples / "yumark-ams.yum").read_text())
    assert len({e["placement"]["page"] for e in entries}) == 1
    sub = next(g for g in marks if g[0] == "期")
    body = next(g for g in marks if g[0] == "そ")
    assert sub[4] == body[4] == "IPAexMincho" and sub[3] < body[3]
    # One source, three actual row rectangles and the tag. No overlap.
    boxes = [e["placement"] for e in entries if e["source"] == entries[-1]["source"]]
    first, mid, last, tag = boxes
    assert first["bottom"] < mid["top"] and mid["bottom"] < last["top"]
    assert abs(first["left"] - 48) < .01
    assert abs(mid["left"] + mid["right"] - first["left"] - tag["right"]) < .01
    assert abs(tag["left"] - last["right"] - 11) < .01
    assert abs(next(g[2] for g in marks if g[0] == "(" and g[1] > 350)
               - [g[2] for g in marks if g[0] == "+"][-1]) < .01

    subprocess.run([binary, "--html", src, html], check=True, timeout=40)
    page = html.read_text()
    assert "<mtable columnalign='left'>" in page and "<mtext>それ以外</mtext>" in page
    assert page.count("<mtable") == 7
    group = page.split("<div class='multline'", 1)[1]
    assert group.count("<math ") == 3 and group.count("class='tag'") == 1
    assert "</math><span class='tag'>(1)</span>" in group

    # Only the last line shares width with the tag. A 28-em row fits
    # the measure but not the measure less the tag and its clearance.
    wide = '"' + '長' * 28 + '"'
    _, marks = render('$$:n\nmultline(' + wide + ', cases(11 & "A  B", 2,))\n$$')
    text = "".join(g[0] for g in marks)
    assert "A  B" in text, repr(text)
    one = next(g for g in marks if g[0] == "1" and g[1] < 345)
    two = next(g for g in marks if g[0] == "2")
    assert abs(one[1] - two[1]) < .01 and one[2] < two[2]
    render('$$:n\nmultline(x,' + wide + ')\n$$', "no room for display label")
    render('$$:n\nmultline(x, y \\label("other"))\n$$', "row label inside a grouped equation")
    # In two columns even an unnumbered display must use the column's
    # own origin and width. Both derivations remain indivisible.
    entries, _ = render(r"""\two_columns(22,20)

$$:
multline(x,y)
$$

$$:
multline(x,y)
$$""")
    a,b,c,d = [e["placement"] for e in entries]
    assert a["left"] == 48 and abs(b["right"] + 22 - c["left"]) < .02
    assert abs(d["right"] - 371.53) < .02 and abs(a["top"] - c["top"]) < .01
    print("Cases, six matrices, body text, multline positions, HTML, source map and diagnostics OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
