"""Inspect actual PDF positions with MuPDF, Asana Math and IPAex Mincho."""
import json
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path


def check(binary, math_font, body_font, directory):
    examples = Path(__file__).resolve().parents[2] / "notes/verification"
    header, marker, _ = (examples / "yumark-math-script.yu").read_text().partition("\n...\n")
    assert marker
    source = directory / "paper.yu"
    pdf = directory / "paper.pdf"

    def render(body, symbols="𝑥𝑦+−=0123456789√()"):
        source.write_text(header + marker + body)
        return subprocess.run(
            [binary, "--flow", source, pdf, symbols, math_font, body_font],
            capture_output=True, text=True, timeout=30,
        )

    def pages(body):
        result = render(body)
        assert result.returncode == 0, result.stderr
        trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
        return [
            [(g.get("unicode"), float(g.get("x")), float(g.get("y")))
             for g in page.findall(".//span/g")]
            for page in trace.findall("page")
        ]

    def near(actual, expected):
        assert abs(actual - expected) < 0.002, (actual, expected)

    [sample] = pages((examples / "yumark-japanese.yum").read_text())
    text = "".join(g[0] for g in sample)
    assert text.startswith("二点の中点") and "𝑥" in text and "𝑦" in text and "\ufffc" not in text

    # Comments are absent from both adjacent cluster ranges. A visible
    # escaped dollar still owns its two source bytes, even after a gap.
    body = "前/* 外 /* 内 */ 後 */後\r\n  // \\absent;\r\n次 // 注\r\n\\$\r\n"
    source.write_bytes((header + marker + body).encode())
    result = subprocess.run(
        [binary, "--map", "--flow", source, pdf, "𝑥", math_font, body_font],
        capture_output=True, text=True, timeout=30, check=True,
    )
    raw = source.read_bytes()
    spans = [e["source"] for e in json.loads(result.stdout)["entries"] if e["kind"] == "literal"]
    assert [raw[s["start"]:s["end"]].decode() for s in spans] == ["前", "後", "次", r"\$"]

    # Measure the same math glyph next to kanji/kana, delimiters and spaces.
    fill = "水" * 28
    [marks] = pages(
        "式$x$を\n「$x$」。\n$x$。\n式 $x$ を\n$x$次\n\n"
        "前の行\n分数$(x_1+x_2)/2$を含む行\n次の行\n\n"
        f"{fill}$x$。次\n\n{fill}「$x$」次"
    )
    assert "".join(g[0] for g in marks[:16]) == "式𝑥を「𝑥」。𝑥。式 𝑥 を𝑥次"
    width = marks[8][1] - marks[7][1]
    near(marks[1][1] - marks[0][1], 11 + 2.75)
    near(marks[2][1] - marks[1][1], width + 2.75)
    near(marks[4][1] - marks[3][1], 11)
    near(marks[5][1] - marks[4][1], width)
    near(marks[11][1] - marks[10][1], 3.19043)
    near(marks[12][1] - marks[11][1], width)
    near(marks[13][1] - marks[12][1], 3.19043)
    # A break before the object removes its quarter em, not the punctuation.
    for left, right in [("𝑥", "。"), ("「", "𝑥")]:
        i = next(i for i, (ch, _, _) in enumerate(marks) if ch == left and marks[i-1][0] == "水")
        near(marks[i][1], marks[0][1])
        assert marks[i-1][2] < marks[i][2] and marks[i+1][0] == right
        near(marks[i+1][2], marks[i][2])

    before, fraction, after = [h for ch, _, h in marks[16:] if ch in "前分次"][:3]
    near(fraction - before, 19)
    # Inline fractions now use script-sized children, so the standard
    # leading suffices for a single fraction next to Japanese text.
    near(after - fraction, 19)

    tall = "\n".join(f"行{i}　長さは$(1/2)/(1/2)$で表す。" for i in range(1, 29))
    first, second = pages(tall)
    for page in (first, second):
        heights = [h for ch, _, h in page if ch == "行"]
        assert len(heights) == 14
        near(heights[0], 86.073)
        for a, b in zip(heights, heights[1:]):
            near(b - a, 32.184)

    # Compare the same limits in an inline expression and a display.
    result = render("式$sum_1^n+integral_0^1$。\n\n$$sum_1^n+integral_0^1$$", "𝑛01+∑∫")
    assert result.returncode == 0, result.stderr
    trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
    glyphs = trace.findall(".//span/g")
    for symbol in ("∑", "∫"):
        inline, display = [i for i, g in enumerate(glyphs) if g.get("unicode") == symbol]
        assert glyphs[inline].get("glyph") != glyphs[display].get("glyph")
        for i in (inline, display):
            x = float(glyphs[i].get("x"))
            w = float(glyphs[i].get("adv")) * 11
            upper = float(glyphs[i+1].get("x"))
            if i == display and symbol == "∑":
                assert x < upper < x + w / 2
            elif symbol == "∫":
                # Both Asana variants have an italic correction of 307/1000 em.
                near(upper, x + w)
                near(float(glyphs[i+2].get("x")), x + w - 0.307 * 11)
            else:
                near(upper, x + w)

    # Rows and cells inside a matrix do not terminate the outer alignment.
    result = render(r"$$x &= mat(1,2;3,4) \ y &= mat(5,6;7,8)$$")
    assert result.returncode == 0, result.stderr
    trace = ET.fromstring(subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf]))
    first, second = [g for g in trace.findall(".//span/g") if g.get("unicode") == "="]
    near(float(first.get("x")), float(second.get("x")))
    assert float(first.get("y")) < float(second.get("y"))
    html = directory / "aligned.html"
    subprocess.run([binary, "--html", source, html], check=True, timeout=30)
    assert html.read_text().count("<mtable>") == 2

    good = pdf.read_bytes()
    result = render("式$" + "1" * 100 + "$。", "1")
    assert result.returncode != 0 and "TooWide" in result.stderr, result.stderr
    assert pdf.read_bytes() == good
    print("Mixed sample, quarter-em gaps, punctuation, baseline clearance, 14+14 lines and oversized box OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(*sys.argv[1:], Path(tmp))
