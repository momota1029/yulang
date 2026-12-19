"""Check progressive slides. Set YUMARK_FONTS and pass yulang and yumark_canvas."""
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from zipfile import ZipFile

from pypdf import PdfReader
from yumark_editor import editor
from yumark_latex import typeset
from yumark_place import canonical, check_command, check_placement, rewrite
from yumark_slides import NS


PANEL = r"\place(x=32, y=65, width=200, height=130){Compass}"
OVERLAY = r"\place(x=56, y=125, width=145, height=52, wrap=false){North}"
PAUSE = r"\pause()"
FOLIO = r'\defer(sample="8/8", html="", folio)'
SOURCE = r"""use std::mark::format::*
use std::mark::slides::*
use std::mark::typeset::*

my folio() = layout::here().show + "/" + layout::pages().show
write_presentation manuscript::get()

...

\slide[Bearings]{
Anchor the map. FOLIO

\pause()

PANEL

\pause()

OVERLAY

Rotate the map.
}

\slide[Route]{
Walk along the trail. FOLIO
}
""".replace("PANEL", PANEL).replace("OVERLAY", OVERLAY).replace("FOLIO", FOLIO)
TEX_SOURCE = SOURCE.replace(" " + FOLIO, "")
SLIDES = [dict(title="Bearings", first=0, end=3), dict(title="Route", first=3, end=4)]
WORDS = {"Bearings": [0, 1, 2], "Anchor": [0, 1, 2], "Compass": [1, 2],
         "North": [2], "Rotate": [2], "Route": [3], "Walk": [3]}


def visible(texts, numbers=True):
    assert len(texts) == 4
    expected = {**WORDS, "1/2": [0, 1, 2], "2/2": [3]} if numbers else WORDS
    for word, pages in expected.items():
        counts = ["".join(t.split()).count(word) for t in texts]
        assert counts == [int(i in pages) for i in range(4)], (word, counts, texts)


def stable(positions):
    for word, pages in WORDS.items():
        found = [i for i, labels in enumerate(positions) if word in labels]
        assert found == pages, (word, found, positions)
        points = {positions[i][word] for i in pages}
        assert len(points) == 1, (word, points)
    # A panel arriving at step two already reserves 200 pt on the left.
    assert abs(positions[0]["Anchor"][0] - 232) < .1, positions[0]
    assert abs(positions[3]["Walk"][0] - 32) < .1, positions[3]


def printed(path, numbers=True):
    xml = subprocess.check_output(["pdftotext", "-bbox", "-enc", "UTF-8", path, "-"], timeout=30)
    pages = ET.fromstring(xml).findall(".//{*}page")
    words = [page.findall("{*}word") for page in pages]
    visible([" ".join(w.text or "" for w in page) for page in words], numbers)
    stable([{w.text: (float(w.get("xMin")), float(w.get("yMin")))
             for w in page if w.text in WORDS} for page in words])


def powerpoint(path):
    texts, positions = [], []
    with ZipFile(path) as package:
        assert package.testzip() is None
        doc = ET.fromstring(package.read("ppt/presentation.xml"))
        assert len(doc.findall("p:sldIdLst/p:sldId", NS)) == 4
        for i in range(1, 5):
            page = ET.fromstring(package.read(f"ppt/slides/slide{i}.xml"))
            texts.append("".join(t.text or "" for t in page.findall(".//a:t", NS)))
            labels = {}
            for shape in page.findall(".//p:sp", NS):
                text = "".join(t.text or "" for t in shape.findall(".//a:t", NS))
                for word in WORDS:
                    if word in text:
                        at = shape.find("p:spPr/a:xfrm/a:off", NS)
                        labels[word] = (int(at.get("x")) / 12700, int(at.get("y")) / 12700)
            positions.append(labels)
    visible(texts)
    stable(positions)


def beamer(tex):
    assert "{beamer}" in tex and tex.count(r"\begin{frame}") == 2
    for stage in (2, 3):
        assert rf"\only<{stage}->" in tex, tex


def bad_sources():
    return [
        SOURCE.replace("Anchor", PAUSE + "\n\nAnchor"),
        SOURCE.replace("Rotate the map.", "Rotate the map.\n\n" + PAUSE),
        SOURCE.replace("Compass", "Dial\n\n" + PAUSE + "\n\nCompass"),
        SOURCE.replace(PAUSE, PAUSE + "\n\n" + PAUSE, 1),
    ]


def cli(binary, folder):
    main = folder / "main.yu"

    def export(kind, source, invalid=False):
        main.write_text(source, encoding="utf-8")
        path = main.with_suffix(kind)
        before = path.read_bytes() if invalid else None
        result = subprocess.run([binary, "-o", path, main], cwd=folder, capture_output=True,
                                text=True, timeout=90)
        if invalid:
            assert result.returncode and "pause requires content" in result.stderr, result.stderr
            assert path.read_bytes() == before
        else:
            assert not result.returncode, result.stderr
        return path

    printed(export(".pdf", SOURCE))
    powerpoint(export(".pptx", SOURCE))
    tex = export(".tex", TEX_SOURCE)
    beamer(tex.read_text(encoding="utf-8"))
    typeset("pdflatex", tex)
    printed(folder / "pdflatex" / "main.pdf", numbers=False)
    for source in bad_sources():
        export(".pdf", source, invalid=True)
        export(".tex", source.replace(" " + FOLIO, ""), invalid=True)


def native(send):
    def build(revision, source):
        reply = send("build", revision, changes={"main.yu": source}, english=True)
        assert "error" not in reply, reply.get("error")
        frame = json.loads(reply["info"])
        data = source.encode()
        first = [data.index(PAUSE.encode()), data.rindex(PAUSE.encode()), data.index(b"\n}\n\n" + rb"\slide") + 1]
        expected = [dict(SLIDES[0], insertions=first), dict(SLIDES[1], insertions=[data.rindex(b"}")])]
        assert frame["slides"] == expected and frame["count"] == 4, frame
        return frame["area"]["panels"]

    panels = build(1, SOURCE)
    views, texts = zip(*(canonical(send, 1, i) for i in range(4)))
    visible(texts)
    pdf = send("pdf", 1)
    visible([p.extract_text() for p in PdfReader(BytesIO(pdf)).pages])

    offsets = {SOURCE.encode().index(word.encode()): word for word in WORDS}
    positions = []
    for i, view in enumerate(views):
        labels = {}
        for entry in view["map"]["entries"]:
            p, span = entry["placement"], entry["source"]
            assert p["page"] == i
            if entry["kind"] == "literal" and span["start"] in offsets:
                labels[offsets[span["start"]]] = p["left"], p["top"]
        positions.append(labels)
    stable(positions)

    # At step three the repeated panel and the new overlay have distinct
    # indices. Moving the repeated panel must not select the overlay.
    assert sorted((p["page"], p["wrap"]) for p in panels) == [(1, True), (2, False), (2, True)]
    for p in panels:
        command = check_command(p, SOURCE, PANEL if p["wrap"] else OVERLAY)
        check_placement(views[p["page"]], p, p["x"], p["y"])
        for i, view in enumerate(views):
            mapped = any(e["source"] == command for e in view["map"]["entries"])
            assert mapped == (i in WORDS["Compass" if p["wrap"] else "North"]), (i, command)
    for index, panel in enumerate(panels):
        if panel["page"] != 2:
            continue
        reply = send("place", 1, panel=index, x=410, y=98)
        assert "error" not in reply, reply.get("error")
        info, view = json.loads(reply["info"]), json.loads(reply["view"])
        assert info["compile"] == info["execute"] == 0 and reply["deferred"] >= 2
        # Transient previews must never offer source edit offsets.
        assert info["slides"] == SLIDES and view["first"] == 2
        check_placement(view, panel, 410, 98)
        expected = [{k: v for k, v in p.items() if k != "source"} for p in panels]
        for original, p in zip(panels, expected):
            if original["source"] == panel["source"]:
                p.update(x=410, y=98)
        assert info["area"]["panels"] == expected
        if panel["wrap"]:
            moved = view
            updated = rewrite(SOURCE, panel, 410, 98)
    assert send("pdf", 1) == pdf
    build(2, updated)
    assert canonical(send, 2, 2)[0]["pages"] == moved["pages"]
    invalid = bad_sources()
    for revision, source in enumerate(invalid, 3):
        error = send("build", revision, changes={"main.yu": source}, english=True)
        assert "pause requires content" in error.get("error", ""), error
    repaired = 3 + len(invalid)
    build(repaired, TEX_SOURCE)
    beamer(send("latex", repaired)["latex"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        cli(Path(sys.argv[1]).resolve(), Path(tmp))
        with editor(Path(sys.argv[2]).resolve(), tmp) as send:
            native(send)
    print("Incremental slide pages, stable geometry, logical folios, PDF, PPTX, Beamer and placement OK")
