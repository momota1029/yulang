"""Check actual paint, text shaping and paragraph layout in the Yumark PDF example."""
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET


def check(binary, math, mincho, gothic, roman, sans, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    assert marker
    source = directory / "paper.yu"
    pdf = directory / "paper.pdf"
    fonts = [gothic, *(f"{roman}-{v}.otf" for v in ("Regular", "Bold", "Italic", "BoldItalic")), sans]

    def render(body, error=None):
        source.write_text(header + marker + body)
        previous = pdf.read_bytes() if error else None
        result = subprocess.run(
            [binary, "--flow", source, pdf, "𝑥𝑦𝑎𝑏𝑐+−=0123456789√()", math, mincho,
             *(arg for f in fonts for arg in ("--body", f))],
            capture_output=True, text=True, timeout=30,
        )
        if error:
            assert result.returncode != 0 and error in result.stderr, result.stderr
            assert pdf.read_bytes() == previous
            return
        assert result.returncode == 0, result.stderr
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return trace.findall("page")

    def ink(item):
        channels = tuple(round(255 * float(x)) for x in item.get("color").split())
        return channels * 3 if len(channels) == 1 else channels

    def marks(page):
        return [
            (g.get("unicode"), span.get("font").split("+")[-1], g.get("glyph"),
             float(g.get("x")), float(g.get("y")), ink(fill))
            for fill in page.findall("fill_text")
            for span in fill.findall("span") for g in span.findall("g")
        ]

    [sample] = render((examples / "yumark-geometry.yum").read_text())
    teal = (0, 112, 109)
    assert {ink(rule) for rule in sample.findall("stroke_path")} == {teal}
    assert any(ch == "面" and font == "IPAexGothic" and rgb == (26, 52, 82)
               for ch, font, _, _, _, rgb in marks(sample))
    assert any(ch == "𝑐" and rgb == teal for ch, _, _, _, _, rgb in marks(sample))

    macros = r"""\my latin (d: _ -> [typography] _) = with_family (fragment d) (faces(2,heavy=3,slanted=4,both=5));
\my sans (d: _ -> [typography] _) = with_body (fragment d) 6;
\my red (d: _ -> [typography] _) = color (fragment d) (rgb {red:180,green:24,blue:14});
\my strong (d: _ -> [typography] _) = bold (fragment d);
\my emph (d: _ -> [typography] _) = italic (fragment d);
\my center (d: _ -> [typography] _) = paragraph (fragment d) (para {align:"center",indent:0,before:11});
\my right (d: _ -> [typography] _) = paragraph (fragment d) (para {align:"right",indent:0,before:8});
\my left (d: _ -> [typography] _) = paragraph (fragment d) (para {align:"left",indent:22,before:4});

"""
    [styled] = render(macros + r"\latin('[A\strong('[B\emph('[C])D])E\emph('[F])])")
    assert [font for _, font, *_ in marks(styled)[:-1]] == [
        f"STIXTwoText-{variant}" for variant in ("Regular", "Bold", "BoldItalic", "Bold", "Regular", "Italic")
    ]
    [plain] = render(macros + r"\sans('[AVoffice])")
    [painted] = render(macros + r"\sans('[A\red('[V])office])")
    for a, b in zip(marks(plain), marks(painted), strict=True):
        assert a[:3] == b[:3] and all(abs(a[i]-b[i]) < 0.007 for i in (3, 4)), (a, b)
        assert b[-1] == ((180, 24, 14) if a[0] == "V" else a[-1])
    render(macros + r"\sans('[of\red('[fi])ce])", "paragraph 1, byte 2: color change inside a glyph cluster")
    render(macros + r"\strong('[水])", "missing bold face")
    render(macros + r"\center('[水])", "InconsistentTypes")

    [page] = render(macros + "\\center('{中})\n\n\\right('{右})\n\n\\left('{" + "水"*30 + "})\n\n普通")
    m = marks(page)
    assert abs(m[0][3] - (419.53-11)/2) < 0.007
    assert abs(m[1][3] - (419.53-48-11)) < 0.007
    assert abs(m[1][4] - m[0][4] - 27) < 0.002
    assert abs(m[2][4] - m[1][4] - 23) < 0.002
    assert m[2][3] == 70 and m[28][4] == m[2][4] and m[29][3] == 48
    assert abs(m[29][4] - m[2][4] - 19) < 0.002 and m[32][3] == 48
    # Room for either block alone. A 500 pt gap must vanish on the second page.
    pages = render(macros.replace("before:8", "before:500") + "\\center('{中})\n\n\\right('{右})")
    first, second = pages
    assert marks(first)[0][4] == marks(second)[0][4] == m[0][4]
    print("Ink, kerning, ligatures, nested faces, paragraph types, indents, alignment and page starts OK")


if __name__ == "__main__":
    if len(sys.argv) != 7:
        sys.exit("usage: yumark_ink.py MATH_PDF ASANA MINCHO GOTHIC STIX_TEXT_PREFIX DEJAVU_SANS")
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
