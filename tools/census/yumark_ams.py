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
    assert group.count("<span data-formula") == 3
    assert "</math></span><span class='tag'>(1)</span>" in group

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

    # Both spellings of a single display. One source range and one tag
    # per formula, even when the two columns need different row counts.
    sample = (examples / "yumark-wrapping.yum").read_text()
    entries, marks = render(sample)
    manuscript = src.read_bytes()
    groups = {}
    for e in entries:
        a, b = e["source"]["start"], e["source"]["end"]
        if manuscript[a:b].startswith(b"$$"):
            groups.setdefault((a, b), []).append(e["placement"])
    square, check1, cube, check2 = groups.values()
    assert len(square) == 3 and len(cube) == 4 and len(check1) == len(check2) == 1
    for rows, left in [(square, 48), (cube, 220.76)]:
        tag = rows[-1]
        assert abs(rows[0]["left"] - left) < .02
        assert abs(tag["left"] - rows[-2]["right"] - 11) < .01
        assert len({b["page"] for b in rows}) == 1
        assert all(a["bottom"] < b["top"] for a, b in zip(rows, rows[1:-1]))
        for row in rows[1:-1]:
            assert any(g == "+" and abs(x - row["left"]) < .01 and row["top"] <= y <= row["bottom"]
                       for g, x, y, *_ in marks)
    assert abs(cube[1]["left"] + cube[1]["right"] - cube[0]["left"] - cube[-1]["right"]) < .01

    # Only the number makes the second copy overflow. Preserve the
    # operator on the next baseline exactly once and keep the tag.
    columns = "\\two_columns(22,16)\n\n"
    exact = '"' + "長" * 11 + '"+x'
    entries, marks = render(columns + f'$${exact}$$\n\n$${exact} \\label("test")$$')
    short, first, last, tag = [e["placement"] for e in entries]
    assert first["bottom"] < last["top"] and short["right"] - short["left"] > 130
    plus = [(x, y) for g, x, y, *_ in marks if g == "+"]
    assert len(plus) == 2
    assert any(abs(x - last["left"]) < .01 and last["top"] <= y <= last["bottom"] for x, y in plus)
    assert abs(tag["left"] - last["right"] - 11) < .01

    # The relation wins over a more even split. No extra operator or
    # gap is painted at a line head.
    entries, marks = render(columns + "$$x=a+b+c+d+e+f+a+b$$")
    first, last = [e["placement"] for e in entries]
    assert first["right"] - first["left"] < 10
    assert [g for g, *_ in marks].count("=") == 1
    assert abs(next(x for g, x, *_ in marks if g == "=") - last["left"]) < .01

    long = "a+b+c+d+e+f+a+b+c+d"
    for expr in ["(" + long + ")", "gather(" + long + ", x)", "x&=" + long]:
        render(columns + "$$" + expr + "$$", "TooWide")
    render(columns + '$$x=-"' + "長" * 10 + '" \\label("u")$$', "no room for display label")
    print("Automatic display breaks, label clearance, atomic groups and unary minus OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
