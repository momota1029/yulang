"""Exercise the slide class through yulang and the native editor.

Set YUMARK_FONTS and pass the yulang and yumark_canvas executables, in that order.
"""
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from zipfile import ZipFile

from pypdf import PdfReader
from yumark_editor import editor
from yumark_latex import typeset


SOURCE = Path(__file__).resolve().parents[2] / "examples/yumark_slides/main.yu"
TITLES = ("線分の中点から曲線を描く", "比率を変えて曲線をたどる")
BODY = ("中央の角を丸くしたい", "一定の比率で分ける")
NS = {"p": "http://schemas.openxmlformats.org/presentationml/2006/main",
      "a": "http://schemas.openxmlformats.org/drawingml/2006/main"}
EPS = .1  # points, including rounding in PDF text extraction


def content(page, text):
    plain = "".join(text.split())
    assert TITLES[page] in plain and BODY[page] in plain, plain
    assert all(label in plain for label in "ABCP"), plain


def wrapped(rows, x):
    # Restrict the comparison to lines wholly inside the exclusion's
    # vertical extent. A line grazing its edge can have taller neighbours.
    beside = [right for top, bottom, right in rows if top >= 90 - EPS and bottom <= 270 + EPS]
    below = [right for top, _, right in rows if top >= 270 - EPS]
    assert beside and x - 36 < max(beside) <= x + EPS, (x, rows)
    assert below and 688 - 36 < max(below) <= 688 + EPS, rows
    return max(beside), max(below)


def printed(pdf, x):
    pages = PdfReader(pdf).pages
    assert len(pages) == 2
    for i, page in enumerate(pages):
        assert (page.mediabox.width, page.mediabox.height) == (720, 405)
        content(i, page.extract_text())
        assert any(op == b"c" for _, op in page.get_contents().operations), i
    # Avoid counting the letters A, B, C and P inside the placed drawing.
    xml = subprocess.check_output(["pdftotext", "-bbox", "-enc", "UTF-8", pdf, "-"], timeout=30)
    first, second = ET.fromstring(xml).findall(".//{*}page")

    def words(page):
        return sorted((float(w.get("yMin")), float(w.get("yMax")), float(w.get("xMax")))
                      for w in page.findall("{*}word") if re.search("[ぁ-鿿]", w.text or ""))

    return wrapped(words(first), x), words(second)


def powerpoint(path):
    labels = {}
    with ZipFile(path) as package:
        assert package.testzip() is None
        presentation = ET.fromstring(package.read("ppt/presentation.xml"))
        assert len(presentation.findall("p:sldIdLst/p:sldId", NS)) == 2
        size = presentation.find("p:sldSz", NS)
        assert (int(size.get("cx")), int(size.get("cy"))) == (720 * 12700, 405 * 12700)
        for index in range(2):
            root = ET.fromstring(package.read(f"ppt/slides/slide{index + 1}.xml"))
            content(index, "".join(t.text or "" for t in root.findall(".//a:t", NS)))
            assert root.findall(".//p:sp/p:spPr/a:custGeom/a:pathLst/a:path", NS), index
            if index == 0:
                for shape in root.findall(".//p:sp", NS):
                    text = "".join(t.text or "" for t in shape.findall(".//a:t", NS))
                    if text in ("A", "B", "C", "P"):
                        pos = shape.find("p:spPr/a:xfrm/a:off", NS)
                        labels[text] = (int(pos.get("x")), int(pos.get("y")))
    assert set(labels) == set("ABCP")
    return labels


def beamer(tex):
    source = tex.read_text(encoding="utf-8")
    assert "{beamer}" in source and source.count(r"\begin{frame}") == 2
    assert r"\begin{tikzpicture}" in source and r"\includepdf" not in source
    # The shared helper runs XeLaTeX twice in an empty folder without shell escape.
    text = typeset("xelatex", tex)
    assert all(title in text for title in TITLES), text
    assert len(PdfReader(tex.parent / "xelatex" / tex.with_suffix(".pdf").name).pages) == 2


def preview(send, revision, source, x):
    reply = send("build", revision, changes={"main.yu": source}, english=True)
    assert "error" not in reply, reply
    frame = json.loads(reply["info"])
    assert (frame["width"], frame["height"], frame["count"]) == (720, 405, 2)
    reply = send("view", revision, first=0, end=2)
    assert "error" not in reply and not reply["patch"], reply.get("error")
    view = json.loads(reply["view"])
    for i, runs in enumerate(reply["selection"]):
        content(i, "".join(run[-1] for run in runs))
        assert any(item[0] == -3 for item in view["pages"][i])
    origin = next(item[1] for item in view["pages"][0] if item[0] == -3)
    offset = source.encode().index(rb"\curve()")
    hit = send("locate", revision, file="main.yu", offset=offset + 1)["hit"]
    assert hit["kind"] == "embedding" and hit["source"]["start"] == offset, hit
    p = hit["placement"]
    assert p["page"] == 0 and x - EPS <= p["left"] < p["right"] <= x + 240 + EPS, p
    assert 90 - EPS <= p["top"] < p["bottom"] <= 270 + EPS, p
    assert abs(origin - p["left"]) < EPS, (origin, p)

    entries = [e["placement"] for e in view["map"]["entries"] if e["kind"] == "literal"]
    limits = wrapped([(v["top"], v["bottom"], v["right"]) for v in entries if v["page"] == 0], x)
    second = [(v["left"], v["top"], v["right"], v["bottom"]) for v in entries if v["page"] == 1]
    assert second
    return (origin, p["left"]), limits, second


def check_live_boxes(send):
    source = r"""use std::mark::format::*
use std::mark::slides::*
use std::mark::typeset::*

my on_page() = layout::here().show + " / " + layout::pages().show
write_presentation manuscript::get()

...

\slide[First]{
\place(x=400, y=90, width=240, height=180){In the panel.}

A $sqrt(9)$ here. \defer(sample="0", html="", on_page)

More words. \glue(stretch=500, shrink=100, 250) Some text.
}

\slide[Second]{
More on \defer(sample="0", html="", on_page)
}
"""
    start = source.encode().index(b"$sqrt")
    reply = send("build", 3, changes={"main.yu": source}, english=True,
                 reveal={"file": "main.yu", "start": start, "end": start + len("$sqrt(9)$")})
    assert "error" not in reply, reply
    panels = json.loads(reply["info"])["area"]["panels"]
    panel, = panels
    assert panel == dict(page=0, first=1, end=2, x=400, y=90, width=240, height=180, wrap=True)
    view = send("view", 3, first=0, end=2)
    first, second = ["".join(run[-1] for run in page) for page in view["selection"]]
    assert "In the panel." in first and "1 / 2" in first and "2 / 2" in second
    draft = send("draft", 3, page=0, text="$sqrt(" + "a b " * 46)
    info = json.loads(draft["info"])
    assert draft["deferred"] >= 2 and info["compile"] == info["execute"] == 0
    assert info["area"]["panels"] == panels and info["count"] == 2


def check(binary, canvas, folder):
    src = folder / "main.yu"
    original = SOURCE.read_text(encoding="utf-8")

    def export(extension, code=original, error=None):
        src.write_bytes(code.encode())
        output = src.with_suffix(extension)
        before = output.read_bytes() if output.exists() else None
        result = subprocess.run([binary, "-o", output, src], cwd=folder, capture_output=True,
                                text=True, timeout=90)
        if error:
            assert result.returncode and error in result.stderr, (error, result.stderr)
            assert (output.read_bytes() if output.exists() else None) == before
        else:
            assert not result.returncode, result.stderr
        return output

    # Move the second, unwrapped diagram across text to exercise overlay
    # behaviour even when the unmodified example has no actual overlap.
    moved = original.replace("x=420", "x=350").replace("x=448", "x=80")
    normal, fixed = printed(export(".pdf"), 420)
    shifted, after = printed(export(".pdf", moved), 350)
    assert shifted[0] < normal[0] - 36, (normal, shifted)
    assert fixed and fixed == after, "wrap=false changed PDF text positions"

    with editor(canvas, folder) as send:
        origin, limits, fixed = preview(send, 1, original, 420)
        pdf = PdfReader(BytesIO(send("pdf", 1)))
        assert len(pdf.pages) == 2
        for i, page in enumerate(pdf.pages):
            content(i, page.extract_text())
        assert "{beamer}" in send("latex", 1)["latex"]
        moved_origin, moved_limits, after = preview(send, 2, moved, 350)
        for a, b in zip(origin, moved_origin):
            assert abs((a - b) - 70) < EPS, (a, b)
        for native, previewed in [(normal, limits), (shifted, moved_limits)]:
            for a, b in zip(native, previewed):
                assert abs(a - b) < EPS, (native, previewed)
        assert fixed == after, "wrap=false changed the second slide's text positions"
        check_live_boxes(send)

    # Same two-axis edit as the desktop drag. The editable drawing labels
    # in PowerPoint move with the vector shapes (12,700 EMU per point).
    dropped = original.replace("x=420, y=90", "x=360, y=110")
    before = powerpoint(export(".pptx"))
    after = powerpoint(export(".pptx", dropped))
    for key, (x, y) in before.items():
        dx, dy = after[key]
        assert abs(dx - x + 60 * 12700) <= 1 and abs(dy - y - 20 * 12700) <= 1
    assert "(360bp,110bp)" in export(".tex", dropped).read_text(encoding="utf-8")
    beamer(export(".tex"))
    export(".other", error="expected a .pdf, .pptx or .tex")
    for writer, suffix, prefix in [
        ("write_slides", ".pdf", b"%PDF"),
        ("write_pptx", ".pptx", b"PK"),
        ("write_beamer", ".tex", b"% !TeX"),
    ]:
        # A fixed writer owns the default extension and honours a literal
        # destination even when its suffix does not match that extension.
        single = folder / (writer + ".yu")
        single.write_text(original.replace("write_presentation", writer), encoding="utf-8")
        subprocess.run([binary, single], cwd=folder, check=True, timeout=90)
        assert single.with_suffix(suffix).read_bytes().startswith(prefix)
        assert export(".dat", single.read_text(encoding="utf-8")).read_bytes().startswith(prefix)
    header = original.split("...", 1)[0] + "...\n\n"
    place = r"\place(x=40,y=80,width=170,height=85){短文}"
    for body, message in [
        (place, "place requires a slide body"),
        (r"\slide[題]{" + place.replace("短文", place) + "}", "place requires a slide body"),
        (r"\slide[題]{" + place.replace("width=170,", "") + "}", "InconsistentTypes"),
        (r"\slide[外]{\slide[内]{本文}}", "unbalanced slide"),
        (r"\slide[題]{" + place.replace("x=40", "x=680") + "}", "placed rectangle outside the page"),
        (r"\slide[題]{" + place.replace("height=85", "height=8") + "}",
         "slide 1: content exceeds placed rectangle"),
        (r"\slide[題]{" + "段落を追加する。" * 120 + "}", "slide 1: content exceeds slide frame"),
    ]:
        export(".pdf", header + body + "\n", message)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp))
    print("Slide layout, editor coordinates, vector PPTX, Beamer and failed exports OK")
