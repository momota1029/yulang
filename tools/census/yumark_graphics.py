"""Exercise the public drawing libraries through a live compiler and a PDF."""
from math import isclose
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader
from yumark_article_chapters import BOOK, editor


EXAMPLES = BOOK.parent / "yumark_graphics"


def drawings(html):
    return [ET.fromstring(svg) for svg in re.findall(r"<svg .*?</svg>", html, re.S)]


def gallery(binary, folder):
    main = folder / "main.yu"
    pdf, html = folder / "main.pdf", folder / "main.html"
    source = (EXAMPLES / main.name).read_text()
    main.write_text(source)
    subprocess.run([binary, "--flow", main, pdf], check=True)
    [page] = PdfReader(pdf).pages
    text = page.extract_text()
    assert all(label in text for label in ("半径", "極座標", "点を結ぶ", "負なら反転")), text
    assert len(page["/Annots"]) >= 3
    with editor(binary, ["--html", main, html]) as build:
        def render(code):
            main.write_text(code)
            result = build()
            assert result["ok"], result
            return html.read_text()

        original = render(source)
        dials, plot, diagram = drawings(original)
        assert [t.text for t in dials.findall("text")] == ["0 度", "15 度", "30 度"]
        assert len(dials.findall("path[@stroke-dasharray]")) == 3
        assert len(plot.findall("path[@fill='#c64f24']")) == 9
        assert any("C" in p.get("d") for p in diagram.findall("path[@stroke]"))
        updated = render(source.replace("frequency = 4", "frequency = 3"))
        new_dials, new_plot, new_diagram = drawings(updated)
        assert ET.tostring(new_dials) != ET.tostring(dials)
        assert ET.tostring(new_plot) != ET.tostring(plot)
        assert ET.tostring(new_diagram) == ET.tostring(diagram)
        assert render(source) == original
        for old, new, error in (
            ("fill=just:ink 220 243 239", "fill=just:ink(-1,-1,-1)", "invalid drawing color"),
            ("samples 144", "samples 0", "plot needs a positive sample count"),
            ("arrow distance xy", "arrow distance distance", "coincident diagram points"),
            ("circle(pt(0,0), 5300)", "circle(pt(0,0), 8300)", "path outside drawing"),
        ):
            main.write_text(source.replace(old, new))
            result = build()
            assert not result["ok"] and error in result["error"], result
            assert html.read_text() == original
        assert render(source) == original


def geometry(binary, folder):
    main, html = folder / "direct.yu", folder / "direct.html"
    source = (EXAMPLES / main.name).read_text()
    main.write_text(source)
    with editor(binary, ["--html", main, html]) as build:
        result = build()
        assert result["ok"], result
        [picture] = drawings(html.read_text())
        circle, arc = picture.findall("path")[-2:]
        assert isclose(float(circle.get("d").split()[0][1:]), 1000/3 + 120)
        assert " 400.5C" in circle.get("d")
        assert arc.get("stroke-width") == "0.25" and arc.get("d").count("C") == 3

        # The inner scale acts first. Neither the text nor the pen scales.
        # The last segment must use the original pen and coordinate space.
        main.write_text((EXAMPLES / "scopes.yu").read_text())
        result = build()
        assert result["ok"], result
        [picture] = drawings(html.read_text())
        first, label, last = picture
        assert first.get("d") == "M5700 4000.5L4200 4400" and first.get("stroke-width") == "52.25"
        assert label.text == "A < B & C" and label.get("font-size") == "920.75"
        assert label.get("x") == "5100" and label.get("y") == "4800"
        assert last.get("d") == "M300 300L500 500" and last.get("stroke-width") == "60"


def endpoints(binary, folder):
    main, html = folder / "endpoints.yu", folder / "endpoints.html"
    # The center midpoint lies inside the target. The data range is tiny
    # compared with its offset. Both cases used to displace visible marks.
    main.write_text(r"""use std::mark::format::*
use std::mark::jlreq::*
use std::mark::drawing::*
use std::mark::diagram::*
use std::mark::plot::*

my edge = drawing 12000 7000:
    my a = pin:pt 3000 3000
    my b = round_node(radius=2000, pt(6000,3000), "")
    arrow a b "f"
    my g = plot_area(pt(25,5500),pt(1025,6500),pt(1000000000000000,0),pt(1000000000000003,1))
    axes g
    paint pen(width=40, ink 0 97 112):graph g 3: \x -> 1.0
    draw: polyline: samples 2 900 100: \x ->
        draw: line(pt(x,2300),pt(x,2400))
        pt(x, 2*x)
    draw: arc(pt(9000,3500), 500, 20, -360)
write_japanese(manuscript::get())

...

\edge;
""")
    subprocess.run([binary, "--html", main, html], check=True)
    [drawing] = drawings(html.read_text())
    _, shaft, head, label, horizontal, vertical, graph, *marks, descending, turn = drawing
    assert [p.get("d") for p in marks] == [f"M{x} 2300L{x} 2400" for x in (900, 500, 100)]
    assert descending.get("d") == "M900 1800L500 1000L100 200"
    assert turn.get("d").count("C") == 4
    assert shaft.get("d").startswith("M3000 3000L")
    assert 3000 < float(shaft.get("d").split("L")[1].split()[0]) < 4000
    assert head.get("d").startswith("M4000 3000L3590 ")
    assert label.get("x") == "3500"
    assert horizontal.get("d") == "M25 6500L1025 6500"
    assert vertical.get("d") == "M25 6500L25 5500"
    points = graph.get("d")[1:].split("L")
    assert len(points) == 4
    for i, point in enumerate(points):
        x, y = map(float, point.split())
        assert isclose(x, 25 + 1000*i/3) and y == 5500


def comparison(binary, folder):
    main = folder / "comparison.yu"
    html, pdf = main.with_suffix(".html"), main.with_suffix(".pdf")
    source = (EXAMPLES / main.name).read_text()
    main.write_text(source)
    subprocess.run([binary, "--flow", main, pdf], check=True)
    [page] = PdfReader(pdf).pages
    assert all(s in page.extract_text() for s in ("高さ", "狭い曲線", "広い曲線"))
    with editor(binary, ["--html", main, html]) as build:
        def render(code):
            main.write_text(code)
            result = build()
            assert result["ok"], result
            [plot] = drawings(html.read_text())
            labels = {label.text: label for label in plot.findall("text")}
            assert labels["高さ"].get("transform").startswith("rotate(-90 ")
            assert "0.5" in labels and "1" in labels and "1.0" not in labels
            blue, orange, background, *keys = plot.findall("path")[-5:]
            assert [k.get("stroke") for k in keys] == [blue.get("stroke"), orange.get("stroke")]
            assert background.get("fill") == "#ffffff"
            assert blue.get("d").count("L") == 100
            return [item.get("d") for item in (blue, orange, background)]

        initial = render(source)
        # Only the blue series samples a shorter interval. The other
        # curve keeps its endpoints and both margins.
        short = render(source.replace("frame, -2, 2, 100", "frame, -1, 1, 100", 1))

        def span(data):
            points = data[1:].split("L")
            return float(points[-1].split()[0]) - float(points[0].split()[0])

        full = render(source.replace("frame, -2, 2, 100", "frame, -2.4, 2.4, 100", 1))
        assert isclose(span(short[0]) * 2, span(initial[0]), abs_tol=0.01)
        assert isclose(span(initial[0]) * 1.2, span(full[0]), abs_tol=0.01)
        assert full[1:] == initial[1:] == short[1:]
        good = html.read_text()
        for limits in ("3, 4", "1, 1", "2, -2", "-3, 1"):
            main.write_text(source.replace("frame, -2, 2,", "frame, " + limits + ",", 1))
            bad = build()
            assert not bad["ok"] and "plot domain must increase" in bad["error"], bad
            assert html.read_text() == good
        edit = render(source.replace("狭い曲線", "少し幅の狭い曲線"))
        assert edit[:2] == initial[:2] and edit[2] != initial[2]
        change = render(source.replace("-2.0 * square", "-3.0 * square"))
        assert change[0] != initial[0] and change[1:] == initial[1:]
        assert render(source) == initial


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        geometry(sys.argv[1], Path(directory))
        endpoints(sys.argv[1], Path(directory))
        comparison(sys.argv[1], Path(directory))
        gallery(sys.argv[1], Path(directory))
    print("Checked fractional geometry, scopes, selectable labels, plotted revisions and recovery.")
