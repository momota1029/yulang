"""Check a two-column survey with a spanning drawing and a computed table."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple
import xml.etree.ElementTree as ET

from pypdf import PdfReader
from yumark_article_chapters import editor


SOURCE = Path(__file__).resolve().parents[2] / "examples/yumark_journal/main.yu"
MEASURE, GUTTER, HEIGHT = 200, 20, 588
WIDTH = 2 * MEASURE + GUTTER
EPS = .01  # point, for coordinates reconstructed from PDF floats


class Box(NamedTuple):
    page: int
    left: float
    right: float
    top: float
    bottom: float


def index(source, entries):
    raw = source.encode()
    sites = defaultdict(set)
    placements = defaultdict(list)
    for entry in entries:
        span, p = entry["source"], entry["placement"]
        text = raw[span["start"]:span["end"]].decode()
        sites[text].add(p["paragraph"])
        placements[p["paragraph"]].append(p)
    boxes = {}
    for number, group in placements.items():
        page, = {p["page"] for p in group}
        boxes[number] = Box(page, min(p["left"] for p in group), max(p["right"] for p in group),
                            min(p["top"] for p in group), max(p["bottom"] for p in group))

    def blocks(prefix):
        name, = [s for s in sites if s.startswith(prefix)]
        return [boxes[i] for i in sorted(sites[name])]

    return boxes, blocks


def printed(pdf, source, entries, moved):
    pages = PdfReader(pdf).pages
    assert len(pages) == 1 + moved
    paper = pages[0].mediabox
    left = (float(paper.width) - WIDTH) / 2
    right = left + MEASURE + GUTTER
    high = (float(paper.height) - HEIGHT) / 2
    boxes, blocks = index(source, entries)
    # Check ink reservations, including the note, across both column widths.
    for box in boxes.values():
        assert left - EPS <= box.left < box.right <= left + WIDTH + EPS, box
        assert high - EPS <= box.top < box.bottom <= high + HEIGHT + EPS, box
    for a, b in combinations(boxes.values(), 2):
        if a.page == b.page and min(a.right, b.right) - max(a.left, b.left) > EPS:
            assert min(a.bottom, b.bottom) - max(a.top, b.top) <= EPS, (a, b)

    figure, figure_title = blocks(r"\wide_figure:profile")
    table, table_title = blocks(r"\wide_table:areas")
    assert blocks(r"\shore;") == [figure]
    assert blocks(r"\measurements()") == [table]
    for panel, title in [(figure, figure_title), (table, table_title)]:
        assert panel.page == title.page == int(moved)
        assert MEASURE < panel.right - panel.left <= WIDTH
        assert abs(panel.left + panel.right - 2 * left - WIDTH) < EPS
        assert panel.bottom < title.top
    assert figure_title.bottom < table.top

    anchor, note = blocks(r"\note(")
    assert anchor.page == note.page == 0 and anchor.bottom < note.top
    assert note.right <= left + MEASURE + EPS
    if moved:
        # The last extra paragraph still fits on page one. The figure
        # and its caption together exceed the remaining height.
        tail = blocks("補")[-1]
        assert tail.page == 0 and high + HEIGHT - tail.bottom < figure_title.bottom - figure.top
        assert abs(figure.top - high) < EPS and abs(note.bottom - high - HEIGHT) < EPS
    else:
        assert abs(note.bottom - figure.top) < 17 and note.bottom < figure.top
        profile, = blocks(r"\profile;")
        first, second = blocks(r"\areas;")
        for name, other in [("survey", profile), ("estimate", first), ("check", second)]:
            heading, = blocks("#:" + name)
            assert abs(heading.left - left) < EPS and abs(other.left - right) < EPS
            assert abs(heading.top - other.top) < EPS, (heading, other)
        assert profile.bottom < figure.top < figure_title.top < first.top
        assert first.bottom < table.top < table_title.top < second.top

    # The figure is referenced forwards. The table is referenced from both sides.
    links = [a.get_object()["/Dest"] for page in pages for a in page["/Annots"]]
    assert len(links) == 4
    for dest, target in zip(links, (note, figure_title, table_title, table_title), strict=True):
        assert dest[0] == pages[target.page].indirect_reference
        assert abs(float(dest[2]) - left) < EPS
        assert abs(float(paper.height) - float(dest[3]) - target.top) < EPS
    text = "".join(pages[int(moved)].extract_text().split())
    assert "図1.1測線と岸の間にできる五つの台形" in text
    assert "表2.1台形の平行な二辺の長さの和と面積" in text
    assert "面積（m²）3244404440200" in text
    assert "7m32m" in text and "面積は200平方メートル" in text


def web(html):
    headings = re.findall(r"<strong id='([^']+)'[^>]*>(.*?)</strong>", html)
    targets = {label: key for key, label in headings}
    links = re.findall(r"<a href='#([^']+)'[^>]*>(.*?)</a>", html)
    assert [label for _, label in links] == ["＊", "図1.1", "表2.1", "表2.1", "＊"]
    assert all(html.count(f"id='{key}'") == 1 for key, _ in links)
    assert all(targets[label] == key for key, label in links[1:-1])
    figure, = re.findall(r"<svg data-source=.*?</svg>", html, re.S)
    table, = re.findall(r"<table .*?</table>", html, re.S)
    assert html.index(figure) < html.index(f"id='{targets['図1.1']}'") < html.index(table)
    assert html.index(table) < html.index(f"id='{targets['表2.1']}'")
    labels = [e.text for e in ET.fromstring(figure).findall("text")]
    assert labels[::2] == [f"{d} m" for d in [3, 5, 6, 4, 7, 3]]
    assert labels[1::2] == [f"{x} m" for x in range(0, 41, 8)]
    cells = [[td.text for td in row] for row in ET.fromstring(table)]
    assert cells[1][1:] == ["8", "11", "10", "11", "10", "50"]
    assert cells[2][1:] == ["32", "44", "40", "44", "40", "200"]


def check(binary, folder):
    src, html, pdf = [folder / f"survey.{suffix}" for suffix in ("yu", "html", "pdf")]
    original = SOURCE.read_text(encoding="utf-8")
    src.write_bytes(original.encode())
    subprocess.run([binary, "--html", src, html], check=True, timeout=90)
    web(html.read_text(encoding="utf-8"))
    with editor(binary, ["--map", "--flow", src, pdf]) as build:
        def render(code):
            src.write_bytes(code.encode())
            result = build()
            assert result["ok"], result.get("error")
            return result["map"]["entries"]

        initial = render(original)
        printed(pdf, original, initial, False)
        # The manuscript can supply its own column start and keep the
        # class's default paper. Only one start should reach the renderer.
        explicit = original.replace("use std::mark::format::*",
                                    "use std::mark::format::*\nuse std::mark::typeset::*")
        explicit = explicit.replace("#:survey", "\\two_columns(20, 17)\n\n#:survey")
        printed(pdf, explicit, render(explicit), False)
        # The fifth ordinate belongs to two trapezoids. Lowering it by
        # one metre removes four square metres from each of them.
        render(original.replace("[3, 5, 6, 4, 7, 3]", "[3, 5, 6, 4, 6, 3]"))
        text = "".join(PdfReader(pdf).pages[0].extract_text().split())
        assert "6m32m" in text and "面積（m²）3244404036192" in text
        assert "面積は192平方メートル" in text

        filler = "補足文。補足文。補足文。補足文。\n\n" * 38
        moved = original.replace(r"\wide_figure:", filler + r"\wide_figure:")
        printed(pdf, moved, render(moved), True)
        previous = pdf.read_bytes()
        narrow = original.replace("use std::mark::table::*", "use std::mark::table::*\nuse std::mark::jlreq::*")
        for bad in [narrow.replace(r"\wide_figure:", r"\figure:"),
                    original.replace(r"\wide_table:", r"\table:"),
                    original.replace("drawing 38000", "drawing 44000")]:
            src.write_bytes(bad.encode())
            result = build()
            assert not result["ok"] and "TooWide" in result["error"], result.get("error")
            assert pdf.read_bytes() == previous
        assert render(original) == initial
    print("Spanning figure and table, column balance, notes, links, page break and recovery OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
