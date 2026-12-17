"""Check the A5 math proof sheet with MuPDF and the two reference fonts."""
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path


def check(binary, asana, stix, directory):
    source = Path(__file__).resolve().parents[2] / "notes/verification/yumark-math-pdf.yu"
    pdf = directory / "proof.pdf"

    def render(symbols):
        return subprocess.run(
            [binary, source, pdf, symbols, asana, stix],
            capture_output=True, text=True, timeout=30,
        )

    result = render("𝑥+12")
    assert result.returncode == 0, result.stderr
    assert result.stderr.strip() == "32 nodes, 46 visible marks"
    first = pdf.read_bytes()
    trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
    [page] = trace.findall("page")
    glyphs = page.findall(".//span/g")
    assert "".join(g.attrib["unicode"] for g in glyphs) == "𝑥+12" * 8
    assert Counter(
        span.attrib["font"].split("+")[-1]
        for span in page.findall(".//span")
        for _ in span.findall("g")
    ) == {"Asana-Math": 16, "STIXTwoMath-Regular": 16}
    strokes = page.findall("stroke_path")
    assert len(strokes) == 14
    # The accent shares the entire first fraction, shifted by 4200/1000 em.
    for original, copy in zip(glyphs[:8], glyphs[8:16], strict=True):
        assert abs(float(original.get("x")) - float(copy.get("x"))) < 0.001
        assert abs(float(copy.get("y")) - float(original.get("y")) - 151.2) < 0.001
    # The rule of each outer fraction uses its own face's MATH constants.
    for stroke, width in zip(strokes[:2], (2.52, 2.448), strict=True):
        assert abs(float(stroke.get("linewidth")) - width) < 0.001
    assert render("𝑥+12").returncode == 0 and pdf.read_bytes() == first
    # Do not silently reinterpret a metric table with a different slot order.
    bad = render("𝑥+21")
    assert bad.returncode != 0 and "expected glyphs" in bad.stderr, bad.stderr
    assert pdf.read_bytes() == first
    print("32 glyphs, 14 strokes, two fonts, stable PDF and rejected slot mismatch")


def check_script(binary, asana, stix, directory):
    source = Path(__file__).resolve().parents[2] / "notes/verification/yumark-math-script.yu"
    pdf = directory / "script.pdf"
    symbols = "𝑥𝑦𝑎𝑏𝑐+−=0123456789√()"

    def render(program, font):
        return subprocess.run(
            [binary, "--layout", program, pdf, symbols, font],
            capture_output=True, text=True, timeout=30,
        )

    def glyphs():
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return [
            (g.get("unicode"), float(span.get("trm").split()[0]), float(g.get("y")), g.get("glyph"))
            for span in trace.findall(".//span")
            for g in span.findall("g")
        ]

    for font, scale, shift in [(asana, 0.73, 0.361), (stix, 0.70, 0.360)]:
        result = render(source, font)
        assert result.returncode == 0, result.stderr
        gs = glyphs()
        assert "".join(g[0] for g in gs) == "𝑥2√𝑥√𝑥2+1𝑥1+𝑥22"
        for i, (_, size, _, _) in enumerate(gs):
            expected = scale * 36 if i in (1, 6, 10, 13) else 36
            assert abs(size - expected) < 0.001
        assert abs(gs[0][2] - gs[1][2] - shift * 36) < 0.001
        assert gs[10][2] > gs[9][2] and gs[13][2] > gs[12][2]
        # The cramped superscript fits under the original radical.
        assert gs[2][3] == gs[4][3]

    # Change only the manuscript, keeping the layout code fixed.
    preamble = source.read_text(encoding="utf-8").split("\n...\n")[0]
    program = directory / "script.yu"
    # Each occurrence must allocate fresh drawing nodes. Compare the shared
    # document path with two ordinary calls to the public layout function.
    body = "\n...\n$$x^2+1$$\n\n$$x^2+1$$\n"
    program.write_text(preamble + body, encoding="utf-8")
    shared = render(program, stix)
    assert shared.returncode == 0, shared.stderr
    twin = pdf.read_bytes()
    header, marker, _ = preamble.partition("emit (output()) 0")
    assert marker
    direct = """
my two () = {
    my m = '$x^2+1$
    my a = layout m
    my b = layout m
    if not (b.id > a.id): builtin::abort "expected fresh nodes"
    my c = stack_boxes 1100 a b
    say ("put " + at c.id (half (11654-c.width)) (half (16535-c.down-c.up) + c.up))
}
emit (two()) 0
"""
    program.write_text(header + direct + body, encoding="utf-8")
    ordinary = render(program, stix)
    assert ordinary.returncode == 0, ordinary.stderr
    assert shared.stderr == ordinary.stderr and pdf.read_bytes() == twin
    # A nested fraction still requires a larger radical in both faces.
    program.write_text(preamble + "\n...\n$sqrt(x)$\n\n$sqrt((x^2+1)/2)$\n", encoding="utf-8")
    for font in (asana, stix):
        assert render(program, font).returncode == 0
        short, tall = [g[3] for g in glyphs() if g[0] == "√"]
        assert short != tall
    program.write_text(preamble + "\n...\n$$y^(x^3)$$\n", encoding="utf-8")
    result = render(program, asana)
    assert result.returncode == 0, result.stderr
    gs = glyphs()
    assert "".join(g[0] for g in gs) == "𝑦𝑥3"
    assert abs(gs[2][1] - 0.60 * 36) < 0.001
    # The manuscript's author-defined square must be interchangeable with
    # writing the power directly, including the selected radical size.
    expanded = source.read_text(encoding="utf-8").replace("square(x)", "x^2")
    program.write_text(expanded, encoding="utf-8")
    assert render(source, asana).returncode == 0
    previous = pdf.read_bytes()
    assert render(program, asana).returncode == 0 and pdf.read_bytes() == previous
    symbols += "𝑖𝑛∑∏∫|‖"

    def proof(body, font, header=preamble):
        program.write_text(header + "\n...\n" + body + "\n", encoding="utf-8")
        result = render(program, font)
        assert result.returncode == 0, result.stderr
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return trace, [
            (g.get("unicode"), float(g.get("x")), float(g.get("y")),
             float(g.get("adv")) * float(span.get("trm").split()[0]))
            for span in trace.findall(".//span") for g in span.findall("g")
        ]

    def center(g):
        return g[1] + g[3] / 2

    for font in (asana, stix):
        _, marks = proof("$mat(x,1;2,x)$", font)
        assert "".join(g[0] for g in marks) == "(𝑥12𝑥)"
        _, a, b, c, d, _ = marks
        assert a[2] == b[2] < c[2] == d[2]
        assert abs(center(a) - center(c)) < 0.04
        assert abs(center(b) - center(d)) < 0.04

        # Both orders for scripts must retain the same limit placement.
        _, marks = proof("$$sum_1^n + product^n_1 + integral_0^1$$", font)
        assert "".join(g[0] for g in marks) == "∑𝑛1+∏𝑛1+∫10"
        for i in (0, 4, 8):
            op, top, bottom = marks[i:i+3]
            assert top[2] < op[2] < bottom[2]
            if i == 8:
                assert center(top) > center(op) and center(bottom) > center(op)
            else:
                assert abs(center(top) - center(op)) < 0.05
                assert abs(center(bottom) - center(op)) < 0.05

        # The assembled sign and fences contribute one character each.
        trace, marks = proof("$$sqrt(mat(mat(1,2;3,4),x;5,6;7,8;9,0))$$", font)
        assert "".join(g[0] for g in marks) == "√((1234)𝑥567890)"
        assert trace.findall(".//fill_path")
        _, marks = proof("$$abs(x/y)+lr(|| x/y ||)$$", font)
        assert "".join(g[0] for g in marks) == "|𝑥𝑦|+‖𝑥𝑦‖"

    standard = symbols
    symbols += "𝑓𝑗𝑧"
    # Independent sums from STIX Two Math. Heights for z^y straddle
    # the 271/1000 em step. z^i uses its upper interval at both heights.
    _, marks = proof(
        "$$z^y+z^i+1^2+f_j$$\n\n"
        "$$f_j^i+f^i_j+x^(f_j)$$\n\n"
        "$$integral_j^i+integral_0^1$$", stix)
    assert "".join(g[0] for g in marks) == "𝑧𝑦+𝑧𝑖+12+𝑓𝑗𝑓𝑖𝑗+𝑓𝑖𝑗+𝑥𝑓𝑗∫𝑖𝑗+∫10"

    def offset(i, j, units):
        measured = (marks[j][1] - marks[i][1]) / 36 * 1000
        assert abs(measured - units) < 0.01, (i, j, measured, units)

    offset(0, 1, 493 + 10 + min(-6, 25))
    offset(3, 4, 493 + 10 + 25 + 8)
    offset(6, 7, 495 - 50)
    offset(9, 10, 577 - 199 - 100)
    for i in (11, 15):
        offset(i, i+1, 577 + 20 + 8)
        offset(i, i+2, 577 - 199 - 100)
    # f at 70%, j at 55%. Round each signed metric separately.
    offset(20, 21, 404 - 139 - 79)
    offset(22, 23, 1032 + 8)
    offset(22, 24, 1032 - 540 - 100)
    offset(26, 27, 1032)
    offset(26, 28, 1032 - 540)

    # The four marks are addressed by their signed attachment points.
    # Glyphs spanning multiple characters retain just one short accent.
    symbols += "𝑣𝑑"
    sample = source.with_name("yumark-math-accents.yum").read_text(encoding="utf-8")
    trace, marks = proof(sample, stix)
    assert "".join(g[0] for g in marks[:11]) == "𝑥\u0302+𝑓\u0302+𝑦\u0303+𝑣\u20d7"
    for i, anchor, lift in [(0, 345, 0), (3, 470, 711-480), (6, 330, 482-480), (9, 320, 0)]:
        offset(i, i+1, anchor + 230)
        assert abs(marks[i][2] - marks[i+1][2] - lift * 0.036) < 0.001
    assert "".join(g[0] for g in marks[18:22]) == "𝑥+𝑦\u20d7"
    offset(18, 21, (559 + 222 + 720 + 222 + 510) // 2 + 230)
    top, bottom = trace.findall(".//stroke_path")
    for line, i, y in [(top, 11, -(558+175+34)), (bottom, 15, 220+175+34)]:
        start, end = line.find("moveto"), line.find("lineto")
        assert abs(float(line.get("linewidth")) - 68 * 0.036) < 0.001
        assert abs(float(start.get("y")) - marks[i][2] - y * 0.036) < 0.001
        assert abs(float(start.get("x")) - marks[i][1]) < 0.001
        assert abs(float(end.get("x")) - marks[i+2][1] - marks[i+2][3]) < 0.001
    html = directory / "accents.html"
    subprocess.run([binary, "--html", program, html], check=True, timeout=30)
    markup = html.read_text(encoding="utf-8")
    assert markup.count("<mo stretchy='false'>") == 7
    assert "<mo stretchy='true'>_</mo></munder>" in markup
    symbols = standard

    def radical(share, right):
        header = preamble.replace("share:500, right:50", f"share:{share}, right:{right}")
        trace, marks = proof("$sqrt(x)$", stix, header)
        bar = trace.find(".//stroke_path")
        start, end = bar.find("moveto"), bar.find("lineto")
        return marks[1][2] - float(start.get("y")), float(end.get("x")) - float(start.get("x"))

    low, short = radical(0, 0)
    high, long = radical(1000, 100)
    mid, _ = radical(500, 50)
    assert low < mid < high and abs(mid - (low + high) / 2) < 0.04
    assert abs(long - short - 3.6) < 0.001
    previous = pdf.read_bytes()
    for expression, message in [
        ("mat(x,1;2)", "unequal matrix row lengths"),
        ("z", "unmeasured glyph"),
    ]:
        program.write_text(preamble + "\n...\n$" + expression + "$\n", encoding="utf-8")
        result = render(program, asana)
        assert result.returncode != 0 and message in result.stderr, result.stderr
        assert pdf.read_bytes() == previous
    print("MathML layout: script sizes, baselines, limits, radicals, fences, matrices and errors checked")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: yumark_math_pdf.py MATH_PDF ASANA_MATH STIX_TWO_MATH")
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
        check_script(*sys.argv[1:], Path(tmp))
