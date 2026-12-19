"""Measure the article template on actual PDFs. See notes/verification/yumark-article."""
import argparse
import json
from pathlib import Path
from subprocess import PIPE, run
import tempfile
import xml.etree.ElementTree as ET

from pypdf import PdfReader


EXAMPLES = Path(__file__).resolve().parents[2] / "notes/verification"
ARTICLE = EXAMPLES / "yumark-article"
SYMBOLS = "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×.,⋅≤≥→∑∫C"


def chars(pdf):
    xml = run(["mutool", "draw", "-q", "-F", "stext", pdf], stdout=PIPE, check=True).stdout
    return [(c.get("c"), i, float(c.get("x")), float(c.get("y")))
            for i, page in enumerate(ET.fromstring(xml).findall("page"))
            for c in page.iter("char") if not c.get("c").isspace()]


def close(x, expected):
    assert abs(x - expected) < .002, (x, expected)


def reference(out, name, width, columns, lines):
    tex = out / (name + ".tex")
    options = ",twocolumn,column_gap=20bp" if columns == 2 else ""
    tex.write_text(
        r"\documentclass[lualatex,article,paper=a4paper,jafontsize=10bp,fontsize=10bp,"
        + f"line_length={width}zw,number_of_lines=38,baselineskip=17bp,twoside{options}"
        + r"]{jlreq}\pagestyle{empty}\begin{document}" + "\n"
        + "".join(r"\noindent " + line + "\\par\n" for line in lines)
        + "\\end{document}\n")
    with (out / (name + ".stdout")).open("w") as log:
        run(["lualatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
             tex.name], cwd=out, stdout=log, timeout=90, check=True)
    return chars(tex.with_suffix(".pdf"))


def check(binary, out, jlreq):
    def font(name):
        return run(["kpsewhich", name], stdout=PIPE, text=True, check=True).stdout.strip()

    header, marker, _ = (EXAMPLES / "yumark-math-script.yu").read_text().partition("emit (output()) 0\n")
    assert marker
    base = header + (ARTICLE / "frame.yu").read_text()
    faces = [SYMBOLS, font("STIXTwoMath-Regular.otf"), font("HaranoAjiMincho-Regular.otf"),
             "--body", font("HaranoAjiGothic-Medium.otf")]

    def render(name, script, error=None):
        source, pdf = (out / (name + ext) for ext in (".yu", ".pdf"))
        source.write_text(base + script)
        previous = pdf.read_bytes() if error and pdf.exists() else None
        r = run([binary, "--map", "--flow", source, pdf, *faces],
                capture_output=True, text=True, timeout=90)
        if error:
            assert r.returncode and error in r.stderr, r.stderr
            assert (pdf.read_bytes() if pdf.exists() else None) == previous
            return
        assert not r.returncode, r.stderr
        (out / (name + ".json")).write_text(r.stdout)
        return pdf, [e["placement"] for e in json.loads(r.stdout)["entries"]]

    def probe(text, layout="a4 {} 42 1", margins="{}", indent=0, first=1):
        return (f"my layout = {layout}\n"
                f'my setup () = page_setup {{area:measure_grid layout,first:{first},position:"none"}} (stock layout {margins})\n'
                f"emit (output_as (body_style layout {indent}) article_block) 0\n"
                "...\n\\body_columns(layout,0,setup())\n\n" + text + "\n")

    for columns, width in [(1, 42), (2, 22)]:
        lines = ["春" * width] * (38 * columns)
        pdf, _ = render(f"grid{columns}", probe("\n".join(lines), f"a4 {{}} {width} {columns}"))
        actual = sorted(chars(pdf))
        left = (595.276 - (columns * width * 10 + (columns - 1) * 20)) / 2
        expected = sorted(("春", 0, left + col * (width * 10 + 20) + i * 10, 110.245 + j * 17)
                          for col in range(columns) for i in range(width) for j in range(38))
        assert len(actual) == len(expected)
        for current, target in zip(actual, expected):
            assert current[:2] == target[:2]
            close(current[2], target[2])
            close(current[3], target[3])
        if jlreq:
            control = sorted(reference(out, f"ref{columns}", width, columns, lines))
            assert len(control) == len(actual)
            assert all(t[:2] == u[:2] for t, u in zip(control, actual))
            delta = max(abs(t[k] - u[k]) for t, u in zip(control, actual) for k in (2, 3))
            assert delta < .002, delta
            print(f"{columns} column(s), {len(actual)} origins, jlreq max delta {delta:.6f} pt")

    # An indented first line holds exactly 41 em. Two lines fill this short frame.
    pdf, _ = render("bound", probe(("春" * 42 + "\n\n") * 2, "a4 {lines:2,} 42 1",
                                    "{inner:70,top:60}", indent=10, first=2))
    glyphs = chars(pdf)
    for page, left in enumerate([105.276, 70]):
        positions = sorted((y, x) for _, i, x, y in glyphs if i == page)
        assert len(positions) == 42
        close(positions[0][1], left + 10)
        close(positions[40][1], left + 410)
        close(positions[41][1], left)
        close(positions[0][0], 68.8)
        close(positions[41][0], 85.8)
    # Each paragraph can move as a whole. Keep the final two lines together.
    lines = ["春"] * 36 + ["春\n春"]
    lines[16] = "$$1/2$$"
    pdf, placements = render("fraction", probe("\n\n".join(lines)))
    assert len(PdfReader(pdf).pages) == 2
    # Pagination balances the pages. A greedy fill need not be optimal.
    assert len([p for p in chars(pdf) if p[0] == "春"]) == 37
    assert len(placements) == 38
    assert placements[-1]["page"] == placements[-2]["page"] == 1
    assert placements[16]["bottom"] - placements[16]["top"] > 17
    assert all(p["top"] >= 101.44 and p["bottom"] <= 740.45 for p in placements)

    # The ideograph protrudes above a low baseline. The descender exceeds
    # the usual depth. Neither condition should expand the opposite side.
    pdf, places = render("up", probe("春\n一", "a4 {ascent:750,} 42 1"))
    close(chars(pdf)[0][3], 101.445 + 8.43)
    close(places[0]["bottom"] - places[0]["top"], 8.43 + 2.5)
    close(places[1]["bottom"] - places[1]["top"], 10)
    pdf, places = render("down", probe("g\n春"))
    close(chars(pdf)[0][3], 110.245)
    assert places[0]["bottom"] > 111.45
    close(places[1]["bottom"] - places[1]["top"], 10)
    render("bad", probe("春", "a4 {} 60 1"), "text frame outside paper")
    render("bad", probe("春", "a4 {lines:0,} 42 1"), "invalid text frame")

    mixed = ["春A風", "春$x$風", "「春」、風", "春" * 42 + "、風", "春" * 41 + "「風」"]
    pdf, _ = render("mixed", probe("\n\n".join(mixed)))
    data = chars(pdf)
    close(data[1][2] - data[0][2], 12.5)
    close(data[4][2] - data[3][2], 12.5)
    close(data[6][2], 82.638)
    close(data[7][2], 92.638)
    close(data[9][2] - data[8][2], 5)
    close(data[-3][2], 82.638)
    assert data[-2][3] == data[-3][3] and data[-4][3] < data[-3][3]
    assert all(a[3] == b[3] for a, b in zip(data, data[1:]) if b[0] == "、")
    if jlreq:
        ref = reference(out, "refmixed", 42, 1, mixed)
        # Latin glyph advances differ by font. Compare origins before those
        # advances, the line breaks and all the Japanese-only rows.
        assert len(data) == len(ref)
        for i, (y, t) in enumerate(zip(data, ref)):
            close(y[3], t[3])
            if i not in (2, 5):
                close(y[2], t[2])
        print("Mixed text, position of 風 after A and x (Yumark, jlreq)",
              [(data[i][2], ref[i][2]) for i in (2, 5)])

    # 4.5 em before the line-start adjustment. The inner bracket retains
    # its full advance unless a break is actually taken there.
    for trim in ["true", "false"]:
        pdf, _ = render("open" + trim, probe("「春」、風\n春「風」",
                        f"a4 {{trim_open:{trim},}} 4 1"))
        items = chars(pdf)
        close(items[0][2], 272.638 if trim == "true" else 277.638)
        close(items[4][3], items[0][3] + (0 if trim == "true" else 17))
        close(items[6][2] - items[5][2], 10)
        close(items[7][2] - items[5][2], 20)

    for style in ["single", "double"]:
        script = "".join((ARTICLE / f).read_text() for f in
                         [style + ".yu", "article.yu", "paper.yum"])
        pdf, placements = render(style, script)
        source = pdf.with_suffix(".yu").read_bytes()
        sites = json.loads(pdf.with_suffix(".json").read_text())["entries"]
        # A display and its right-hand number share one source range.
        displays = {}
        for site, box in zip(sites, placements):
            span = site["source"]
            if source[span["start"]:span["end"]].startswith(b"$$"):
                displays.setdefault(span["start"], []).append(box)
        assert len(displays) == 3
        for boxes in displays.values():
            body = min(boxes, key=lambda b: b["left"])
            x = (body["right"] + body["left"]) / 2
            close(abs(x - 297.638), 0 if style == "single" else 120)
        reader = PdfReader(pdf)
        assert len(reader.pages) == 1 and reader.pages[0].get("/Annots")
        text = "".join(g[0] for g in chars(pdf))
        assert "余白の二乗和" in text and "ここでは全行" in text
        html = pdf.with_suffix(".html")
        run([binary, "--html", pdf.with_suffix(".yu"), html], check=True, timeout=90)
        assert "余白の二乗和" in html.read_text() and "<math" in html.read_text()
    print("Article measures, mirroring, overflow, ink extents, spacing and both templates OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--jlreq", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        output = args.out or Path(tmp)
        output.mkdir(exist_ok=True, parents=True)
        check(args.binary.resolve(), output, args.jlreq)
