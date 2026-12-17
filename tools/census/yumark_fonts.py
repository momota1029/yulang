"""Check scoped typography with MuPDF and the four sample fonts."""
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET


def check(binary, asana, mincho, stix, gothic, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    assert marker
    source = directory / "paper.yu"
    pdf = directory / "paper.pdf"

    def render(body, policy="body smaller", error=None):
        source.write_text(header.replace("spacing body smaller", f"spacing {policy}") + marker + body)
        result = subprocess.run(
            [binary, "--flow", source, pdf, "𝑥𝑦+−=0123456789√()", asana, mincho,
             "--math", stix, "--body", gothic],
            capture_output=True, text=True, timeout=30,
        )
        if error:
            assert result.returncode != 0 and error in result.stderr, result.stderr
            return
        assert result.returncode == 0, result.stderr
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        [page] = trace.findall("page")
        return [
            (g.get("unicode"), span.get("font").split("+")[-1], float(span.get("trm").split()[0]),
             float(g.get("x")), float(g.get("y")))
            for span in page.findall(".//span") for g in span.findall("g")
        ]

    def near(actual, expected):
        # Run positions are rounded to units of the first body font.
        assert abs(actual - expected) < 0.007, (actual, expected)

    sample = render((examples / "yumark-fonts.yum").read_text())
    assert sample[0][:3] == ("二", "IPAexGothic", 19)
    assert sample[-2][:3] == ("5", "STIXTwoMath-Regular", 16)
    assert sample[-1][:3] == ("1", "IPAexMincho", 11)

    body = r"""\my inner (d: _ -> [typography] _) = with_size (with_body (with_math (fragment d) 1) 1) 16;
\my protected d = with_size (fragment d) 16;

前\inner('[中央$x^2$])後$x^2$。

保\protected('[護])。

式\inner('[$x$])。

」\inner('[「])"""
    marks = render(body)
    assert "".join(g[0] for g in marks) == "前中央𝑥2後𝑥2。保護。式𝑥。」「1"
    assert marks[0][1:3] == marks[5][1:3] == marks[10][1:3] == ("IPAexMincho", 11)
    assert marks[1][1:3] == marks[2][1:3] == ("IPAexGothic", 16)
    assert marks[3][1:3] == ("STIXTwoMath-Regular", 16)
    assert marks[6][1:3] == ("Asana-Math", 11)
    near(marks[4][2], 16 * 0.70)
    near(marks[7][2], 11 * 0.73)
    near(marks[3][4] - marks[4][4], 16 * 0.360)
    near(marks[6][4] - marks[7][4], 11 * 0.361)
    near(marks[3][3] - marks[2][3], 16 + 4)
    near(marks[13][3] - marks[12][3], 11 + 2.75)
    near(marks[16][3] - marks[15][3], 5.5)
    alt = render(body, "math separate")
    near(alt[13][3] - alt[12][3], 11 + 4)
    near(alt[16][3] - alt[15][3], 11)

    # Compare against the same font's natural Latin advances.
    marks = render("第3章。aé漢Ａ字１本、X円。\n\nA3B。第 3章\n\néA")
    x = [m[3] for m in marks]
    near(x[1] - x[0], 13.75)
    near(x[2] - x[1] - (x[17] - x[16]), 2.75)
    near(x[6] - x[5] - (x[-2] - x[-3]), 2.75)
    for i in [3, 6, 7, 8, 9, 10, 11, 19]:
        near(x[i+1] - x[i], 11)
    marks = render(r"字\with_size(fragment('[A]),16)字")
    near(marks[1][3] - marks[0][3], 13.75)
    # 28 ideographs and A3 would fit without the quarter em.
    marks = render("あ" * 28 + "A3")
    assert marks[28][4] > marks[27][4]
    near(marks[28][3], 48)

    # Twenty 20 pt ideographs cannot fit the 323.53 pt text area.
    big = render(r"\with_size(fragment('[" + "水" * 20 + "]),20)")
    assert len({y for ch, _, _, _, y in big if ch == "水"}) == 2
    good = pdf.read_bytes()
    for func, value, text, error in [
        ("with_size", 0, "水", "invalid font size"),
        ("with_body", 2, "水", "Font"),
        ("with_math", 2, "$x$", "unknown math font"),
    ]:
        render(f"\\{func}(fragment('[{text}]),{value})", error=error)
        assert pdf.read_bytes() == good
    print("Scoped faces, sizes, metrics, hygiene, spacing, wrapping and invalid selections OK")


if __name__ == "__main__":
    if len(sys.argv) != 6:
        sys.exit("usage: yumark_fonts.py MATH_PDF ASANA MINCHO STIX GOTHIC")
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
