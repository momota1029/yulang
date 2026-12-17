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


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: yumark_math_pdf.py MATH_PDF ASANA_MATH STIX_TWO_MATH")
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
