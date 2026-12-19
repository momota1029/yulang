"""Compare a short English manuscript with XeLaTeX. Pass yulang and yumark_canvas."""
from collections import defaultdict
from io import BytesIO
from itertools import accumulate
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch
import xml.etree.ElementTree as ET

from pypdf import PdfReader
from yumark_editor import editor


SAMPLE = Path(__file__).resolve().parents[2] / "examples/yumark_english/main.yu"
SOURCE = SAMPLE.read_text(encoding="utf-8")
START, BODY = SOURCE.rsplit("{\n", 1)
BODY = BODY.removesuffix("}\n").strip()


def faces(directory):
    # Install the comparison faces into the editor's two body slots only in
    # this test directory. The normal distribution keeps its Japanese fonts.
    for slot, name in [
        ("HaranoAjiMincho-Regular.otf", "lmroman10-regular.otf"),
        ("HaranoAjiGothic-Medium.otf", "lmroman10-bold.otf"),
        ("latinmodern-math.otf", "latinmodern-math.otf"),
    ]:
        path = subprocess.check_output(["kpsewhich", name], text=True, timeout=20).strip()
        shutil.copyfile(path, directory / slot)


def reference(directory):
    tex = directory / "reference.tex"
    tex.write_text(r"""\documentclass{article}
\usepackage{fontspec}
\setmainfont{lmroman10-regular.otf}
\usepackage[paperwidth=234bp,paperheight=256bp,margin=32bp]{geometry}
\pagestyle{empty}
\hyphenation{light-house instruments}
\begin{document}
\fontsize{10bp}{14bp}\selectfont
\parindent=0pt
\topskip=8.8bp
""" + BODY + "\n\\end{document}\n", encoding="utf-8")
    result = subprocess.run(
        ["xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", tex.name],
        cwd=directory, capture_output=True, timeout=90,
    )
    assert not result.returncode and b"Overfull" not in result.stdout, result.stdout[-1000:]
    return tex.with_suffix(".pdf")


def plain(text):
    # Line-oriented extractors can add newlines or elide the space at a wrap.
    # Never discard hyphens, accents, punctuation, or expand ligatures here.
    return "".join(text.split())


def extracted(pdf):
    page, = PdfReader(pdf).pages
    fonts = page["/Resources"]["/Font"].get_object()
    for font in fonts.values():
        face = font.get_object()
        assert "LMRoman10-Regular" in face["/BaseFont"] and "/ToUnicode" in face, face
    sizes = [float(args[1]) for args, op in page.get_contents().operations if op == b"Tf"]
    assert sizes and all(abs(size - 10) < .01 for size in sizes), sizes
    return page.extract_text()


def words(pdf):
    # Poppler's default prose reconstruction strips even author-written
    # line-end hyphens, so use the literal word boxes instead.
    raw = subprocess.check_output(["pdftotext", "-bbox", "-enc", "UTF-8", pdf, "-"], timeout=30)
    page, = ET.fromstring(raw).findall(".//{*}page")
    assert (float(page.get("width")), float(page.get("height"))) == (234, 256)
    lines = defaultdict(list)
    for w in page.findall("{*}word"):
        lines[float(w.get("yMin"))].append(w)
    result = []
    for y, line in sorted(lines.items()):
        left, right = float(line[0].get("xMin")), float(line[-1].get("xMax"))
        assert abs(left - 32) < .05 and right <= 202.05, (y, left, right)
        result.append((y, right - left, "".join(w.text for w in line)))
    for a, b in zip(result, result[1:]):
        assert abs(b[0] - a[0] - 14) < .05, (a, b)
    starts = [float(w.get("xMin")) for _, line in sorted(lines.items()) for w in line]
    return result, starts


def boundaries(lines, tex=False):
    # Compare positions in the original prose, regardless of how many
    # lines each engine used. XeLaTeX emits the extra hyphen as a glyph.
    text = plain(BODY)
    paragraphs = set(accumulate(len(plain(p)) for p in BODY.split("\n\n")))
    ends = {}
    at = 0
    for _, width, line in lines:
        if tex and line.endswith("-") and not text.startswith(line, at):
            line = line[:-1]
        assert text.startswith(line, at), (at, line, text[at:])
        at += len(line)
        if at in paragraphs:
            continue
        ends[at] = width
    assert at == len(text)
    return ends


def compare(binary, directory):
    pdf = directory / "field.pdf"
    run = subprocess.run([binary, "-o", pdf, SAMPLE], cwd=directory, text=True, capture_output=True,
                         timeout=90)
    assert not run.returncode, run.stderr
    actual, x = words(pdf)
    assert plain(extracted(pdf)) == plain(BODY)
    tex = reference(directory)
    expected, tx = words(tex)
    assert plain(extracted(tex)) == "".join(row for _, _, row in expected)
    here, there = boundaries(actual), boundaries(expected, tex=True)
    assert here.keys() == there.keys(), (actual, expected)
    assert len(here) == 8 and len(actual) == len(expected) == 10
    assert all(abs(w - 170) < .05 for w in there.values()), there
    for (y, width, line), (ty, tw, other) in zip(actual, expected):
        assert abs(y - ty) < .05, (y, ty)
        if line != other:
            # Latin Modern Roman 10 has a 333/1000 em hyphen. Only its
            # outline appears in the Yumark PDF, outside the text box.
            assert other == line + "-", (line, other)
            raster(pdf, 32 + width, y + 8)
            width += 3.33
        assert abs(width - tw) < .05, (line, width, tw)
    assert len(x) == len(tx)
    drift = max(abs(a - b) for a, b in zip(x, tx))
    print(f"Latin Modern Roman 10 bp, 170 bp measure. {len(actual)} lines, "
          f"{len(here)} shared internal breaks. Maximum shift across {len(x)} word starts "
          f"was {drift:.2f} bp")


def narrow(word, exception):
    # One word wider than a 60 bp line. Replace only the test copy of
    # the frame; both fragments fit and have a single intended breakpoint.
    start = START.replace("17, 1)", "6, 1)").replace("width:234", "width:124")
    start = start.replace('"light-house", "instruments"', exception)
    return start + "{" + word + "}\n"


def raster(pdf, x, baseline):
    # Look for the actual ink in a 4 by 5 bp crop after the last source
    # cluster. A vector outline has no text box in the PDF.
    raw = subprocess.check_output([
        "pdftoppm", "-singlefile", "-gray", "-r", "288", "-x", str(round(x * 4)),
        "-y", str(round(baseline * 4) - 20), "-W", "16", "-H", "20", pdf,
    ], timeout=30)
    header, size, maximum, data = raw.split(b"\n", 3)
    assert (header, size, maximum) == (b"P5", b"16 20", b"255")
    ink = [(i % 16, i // 16) for i, pixel in enumerate(data) if pixel < 128]
    assert ink and len({x for x, _ in ink}) > len({y for _, y in ink}), ink


def session(send, directory):
    def check(revision, source, text):
        reply = send("build", revision, changes={"main.yu": source}, english=True)
        assert "error" not in reply, reply.get("error")
        assert json.loads(reply["info"])["count"] == 1
        view = send("view", revision, first=0, end=1, reset=True)
        selection, = view["selection"]
        selected = "".join(s[-1] for s in selection)
        assert plain(selected) == plain(text), selected
        pdf = send("pdf", revision)
        decoded = extracted(BytesIO(pdf))
        assert plain(decoded) == plain(text), decoded
        if " " not in text:
            assert selected == text and "".join(decoded.splitlines()) == text, (selected, decoded)
        data = json.loads(view["view"])
        entries = [e for e in data["map"]["entries"] if e["kind"] == "literal"]
        source = source.encode()
        mapped = b"".join(source[e["source"]["start"]:e["source"]["end"]] for e in entries)
        assert plain(mapped.decode()) == plain(text), mapped
        return pdf, data["pages"][0], entries

    check(1, SOURCE, BODY)
    marks = []
    for revision, word, exception in [
        (2, "photogrammetry", '"photo-grammetry"'),
        (3, "photo-grammetry", '"photo", "grammetry"'),
    ]:
        source = narrow(word, exception)
        pdf, glyphs, entries = check(revision, source, word)
        rows = defaultdict(list)
        for e in entries:
            rows[e["placement"]["row"]].append(e)
        first, second = rows.values()
        start = source.encode().index(word.encode())
        cut = first[-1]["source"]["end"]
        assert source.encode()[start:cut].decode() == word.split("grammetry")[0]
        assert second[0]["source"]["start"] == cut
        last = first[-1]["placement"]
        x = last["right"] if revision == 2 else last["left"]
        mark, = [g for g in glyphs if abs(g[1] - x) < .02 and last["top"] < g[2] < last["bottom"]]
        pdf_file = directory / f"word{revision}.pdf"
        pdf_file.write_bytes(pdf)
        raster(pdf_file, x, mark[2])
        raw = subprocess.check_output(["pdftotext", "-bbox", pdf_file, "-"], timeout=30)
        words = [w.text for w in ET.fromstring(raw).findall(".//{*}word")]
        assert words == [word.removesuffix("grammetry"), "grammetry"], words
        marks.append(mark)
    automatic, literal = marks
    assert automatic[0] == literal[0] and automatic[3:] == literal[3:], marks
    assert all(abs(a - b) < .02 for a, b in zip(automatic[1:3], literal[1:3])), marks

    blocked = narrow("photogrammetry", '"photogrammetry"')
    error = send("build", 4, changes={"main.yu": blocked}, english=True)
    assert "TooWide" in error.get("error", ""), error


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, YUMARK_FONTS=tmp):
        directory = Path(tmp)
        faces(directory)
        compare(Path(sys.argv[1]).resolve(), directory)
        with editor(Path(sys.argv[2]).resolve(), directory) as send:
            session(send, directory)
    print("English justification, visible line-end hyphens, Unicode, selection and source ranges OK")
