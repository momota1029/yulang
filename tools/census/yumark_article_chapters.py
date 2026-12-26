"""Check the multi-file paper against cold builds or compare two release sessions."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time
import xml.etree.ElementTree as ET

from pypdf import PdfReader
from yumark_article import SYMBOLS, chars
from yumark_session import timings

BOOK = Path(__file__).resolve().parents[2] / "examples/yumark_article"


def fonts():
    def font(name):
        return subprocess.check_output(["kpsewhich", name], text=True).strip()
    return [SYMBOLS, font("latinmodern-math.otf"), font("HaranoAjiMincho-Regular.otf"),
            "--body", font("HaranoAjiGothic-Medium.otf")]


@contextmanager
def editor(binary, args, log=None):
    with subprocess.Popen([binary, "--session", *args], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=log, text=True) as process:
        def build():
            process.stdin.write("build\n")
            process.stdin.flush()
            return json.loads(process.stdout.readline())
        try:
            yield build
        finally:
            process.stdin.close()
            process.wait(timeout=10)
        assert process.returncode == 0


def revisions(method):
    original = method.read_text()
    # One glyph, with no change to the value of the sum.
    changed = original.replace("1^2+", "1^3+")
    assert sum(x != y for x, y in zip(original, changed, strict=True)) == 1
    inserted = changed.replace("#:cost ", "#:setup 準備\n\n段落の条件を固定する。\n\n#:cost ")
    yield "original", original, False, 2
    yield "formula", changed, True, 2
    yield "section", inserted, False, 3


def check_experiment(html, pdf, glyphs, table, figure, same_cost):
    # Independent list of page lengths from the fixed-line worked example.
    lengths = [(3, 4, 6), (3, 6, 4), (5, 2, 6), (5, 4, 4), (5, 5, 3), (5, 6, 2)]
    rows = [["一頁目", "二頁目", "三頁目", "全ページ", "末尾を除く"]]
    for pages in lengths:
        cost = sum((6 - n)**2 for n in pages)
        other = cost if same_cost else cost - (6 - pages[-1])**2
        rows.append(list(map(str, (*pages, cost, other))))
    assert [re.findall(r"<td>(.*?)</td>", row) for row in re.findall(r"<tr>(.*?)</tr>", html)] == rows

    # Read cells by baseline and inter-column gaps, preserving multi-digit scores.
    printed = {}
    previous = 0
    for c, page, x, y in glyphs:
        if page == table["page"] and table["top"] <= y <= table["bottom"]:
            row = printed.setdefault(y, [])
            if not row or x - previous > 15:  # 10 pt type, 20 pt column gap
                row.append("")
            row[-1] += c
            previous = x
    assert list(printed.values()) == rows, printed

    check_diagram(html, pdf, figure, same_cost)


def check_diagram(html, pdf, figure, same_cost):
    [svg] = re.findall(r"<svg [^>]*stroke='currentColor'[^>]*>.*?</svg>", html, re.S)
    lines = [tuple(int(line.get(k)) for k in ("x1", "y1", "x2", "y2"))
             for line in ET.fromstring(svg).findall("line")]
    # Each paper has a left and right edge. Count only strokes inside the frame.
    edges = sorted((min(y, v), max(y, v), x) for x, y, u, v in lines if x == u)
    assert len(edges) == 12
    upper = (5, 4, 4)
    lower = upper if same_cost else (5, 6, 2)
    for i, pages in enumerate([upper, lower]):
        start = 0
        for j, count in enumerate(pages):
            k = 6*i + 2*j
            (top, bottom, left), (_, _, right) = edges[k:k+2]
            strokes = sorted((y, x) for x, y, u, v in lines
                             if top < y < bottom and y == v and left < x < u < right)
            assert len(strokes) == count
            margin = min(x for _, x in strokes)
            assert [start+n for n, (_, x) in enumerate(strokes) if x > margin] == [
                n for n in (0, 3, 7) if start <= n < start + count]
            start += count

    # The 10 pt drawing uses thousandths of an em in HTML and points in PDF.
    # Compare all strokes relative to the first corner, allowing for baseline placement.
    trace = subprocess.check_output(["mutool", "draw", "-q", "-F", "trace", pdf,
                                     str(figure["page"] + 1)])
    drawn = []
    for path in ET.fromstring(trace).iter("stroke_path"):
        a, b = path.find("moveto"), path.find("lineto")
        if a is not None and b is not None and figure["top"] - 3 < float(a.get("y")) < figure["bottom"]:
            drawn.append(tuple(float(pt.get(axis)) for pt in (a, b) for axis in ("x", "y")))
    for segment, stroke in zip(lines, drawn, strict=True):
        for i, (s, d) in enumerate(zip(segment, stroke)):
            assert abs((s - lines[0][i % 2]) / 100 - (d - drawn[0][i % 2])) < .02


def check_links(html, pdf, mapping, section, same_cost):
    headings = ["どこで段落を切れるか", "余白を数える", "六通りの配置を比べる", "最終ページを除くとき", "参考文献"]
    if section == 3:
        headings.insert(1, "準備")
    titles = [f"{i}　{title}" for i, title in enumerate(headings, 1)]
    label = f"式({section}.1)"
    links = re.findall(r"<a href='#(p\d+)'[^>]*>([^<]*)</a>", html)
    targets = re.findall(r"<strong id='(p\d+)'[^>]*>([^<]*)</strong>", html)
    theorem, table, figure = f"定理{section}.1", f"表{section+1}.1", f"図{section+1}.1"
    assert [s for _, s in targets] == (titles[:section] + [theorem, titles[section], table, figure]
                                        + titles[section+1:] + ["[1]", "[2]"]), targets
    anchors = {s: key for key, s in targets}
    assert len(set(anchors.values())) == len(targets)
    [eq] = re.findall(r"<div class='equations derivation' id='(p\d+)'[^>]*data-file='method.yu'", html)
    anchors[label] = eq
    anchors["第1節"] = anchors[titles[0]]
    refs = titles + ["[1]", label, theorem, label, table, "[2]", figure, table, figure, "第1節", "[1]"]
    assert links == [(anchors[s], s) for s in refs], links
    assert re.findall(r"<span class='tag'[^>]*>([^<]+)</span>", html) == [label[1:]]
    assert "href='#n0'" in html and "id='n0'" in html
    assert "data-file='introduction.yu'" in html and "data-file='conclusion.yu'" in html
    glyphs = chars(pdf)
    body = "".join(c[0] for c in glyphs)
    for s in (theorem, table, figure, "[1]", "[2]"):
        assert body.count(s) == refs.count(s) + 1, s
    for text in (body, "".join(re.sub(r"<[^>]*>", "", html).split())):
        assert text.count("証明") == text.count("□") == 1
        assert text.index("証明") < text.index("□") < text.index("一頁目")
        assert text.index("[1]Yulang「固定行の改ページ」") < text.index("[2]Yulang「固定行の改ページと最適性」")
    assert body.count(label) == 2 and "第1節" in body, body
    files = {p: p.read_bytes() for p in Path(mapping["file"]).parent.glob("*.yu")}
    by_site = {}
    for e in mapping["entries"]:
        path = Path(e.get("file", mapping["file"]))
        a, b = e["source"]["start"], e["source"]["end"]
        assert 0 <= a < b <= len(files[path])
        raw = files[path][a:b].decode()
        if e["kind"] == "embedding":
            pos = e["placement"]
            by_site.setdefault((path.name, raw), {}).setdefault(pos["paragraph"], pos)
    for cmd in (r"\ref:costall;", r"\ref:minimum;", r"\bib:rules"):
        assert ("introduction.yu", cmd) in by_site
    for cmd in (r"\ref:rule;", r"\ref:scores;", r"\ref:pages;", r"\bib:rules;"):
        assert ("conclusion.yu", cmd) in by_site
    for cmd in (r"\costall;", r"\scores;", r"\bib:check;", r"\pages;"):
        assert ("method.yu", cmd) in by_site
    table_cmd = r"\table:scores[各ページの行数と余白の二乗和]{\score_rows()}"
    figure_cmd = r"\figure:pages[余白の数え方による最適配置の違い]{\diagram()}"
    [grid, table_caption] = by_site["method.yu", table_cmd].values()
    [drawing, figure_caption] = by_site["method.yu", figure_cmd].values()
    [rules, check] = by_site["conclusion.yu", r"\books()"].values()
    assert grid["page"] == table_caption["page"] and drawing["page"] == figure_caption["page"]
    check_experiment(html, pdf, glyphs, grid, drawing, same_cost)
    pages = PdfReader(pdf).pages
    destinations = []
    for page in pages:
        for ref in page.get("/Annots", []):
            dest = ref.get_object()["/Dest"]
            destinations.append((dest[0].idnum, float(dest[3])))

    def destination(item):
        page = pages[item["page"]]
        return page.indirect_reference.idnum, float(page.mediabox.height) - item["top"]

    def matches(actual, expected):
        return actual[0] == expected[0] and abs(actual[1] - expected[1]) < .02

    def positions(prefix, suffix=""):
        [group] = [v for (_, k), v in by_site.items() if k.startswith(prefix) and k.endswith(suffix)]
        return group.values()

    # The title and page number in each outline row link to the same heading.
    for i, title in enumerate(headings):
        [pos] = positions("#", title)
        assert all(matches(destinations[j], destination(pos)) for j in (2*i, 2*i+1))
        assert body.count(titles[i].replace("　", "")) == 2
        assert titles[i].replace("　", "") + str(pos["page"] + 1) in body
    [intro] = positions("#:rule ")
    [formula] = by_site["method.yu", "$$:costall\nC=sum_(i=1)^3 (6-n_i)^2\n$$"].values()
    [claim] = positions(r"\claim:minimum{")
    [proof, calculation, qed] = positions(r"\proof(", "}")
    [mark, footnote] = positions(r"\note(")
    assert claim["page"] == proof["page"] == calculation["page"] == qed["page"]
    assert proof["paragraph"] < calculation["paragraph"] < qed["paragraph"]
    assert mark["page"] == footnote["page"]
    assert sum(matches(d, destination(formula)) for d in destinations) == 2
    assert destinations[-2] == destinations[0]  # Conclusion and outline both link to section one.
    expected = [rules, formula, claim, footnote, formula, table_caption, check,
                figure_caption, table_caption, figure_caption, intro, rules]
    for d, pos in zip(destinations[2*len(headings):], expected, strict=True):
        assert matches(d, destination(pos)), (d, pos)


def edits(folder):
    method = folder / "method.yu"
    for name, text, hit, section in revisions(method):
        method.write_text(text)
        yield name, hit, section
    # Change only the nested dependency. In this copy both columns count the last page.
    experiment = folder / "experiment.yu"
    experiment.write_text(experiment.read_text().replace("except_last:first_two", "except_last:total"))
    yield "experiment", False, section


def check(binary, folder):
    main = folder / "main.yu"
    pdf, html = folder / "edited.pdf", folder / "edited.html"
    flow = ["--map", "--flow", main, pdf, *fonts()]
    web = ["--html", main, html]
    with editor(binary, flow) as paper, editor(binary, web) as page:
        previous = (b"", b"")
        for name, hit, section in edits(folder):
            result, browser = paper(), page()
            for answer in (result, browser):
                assert answer["ok"] and answer["reused"] == hit, (name, answer.get("error"))
            if name != "original":
                assert result["reused_paragraphs"] > 0
            fresh = folder / "fresh.pdf"
            cold = subprocess.check_output([binary, *flow[:3], fresh, *flow[4:]], timeout=60)
            subprocess.run([binary, *web[:2], fresh.with_suffix(".html")], check=True, timeout=60)
            assert result["map"] == json.loads(cold)
            assert pdf.read_bytes() == fresh.read_bytes() != previous[0]
            assert html.read_bytes() == fresh.with_suffix(".html").read_bytes() != previous[1]
            check_links(html.read_text(), pdf, result["map"], section, name == "experiment")
            previous = pdf.read_bytes(), html.read_bytes()
            print(name, "reused code", hit, "reused paragraphs", result["reused_paragraphs"])
        for filename, old, new, key in [
            ("method.yu", "$$:costall", "$$:missing", "costall"),
            ("introduction.yu", r"\ref:costall;", r"\ref:missing;", "missing"),
            ("conclusion.yu", '"rules"', '"missing"', "rules"),
        ]:
            source = folder / filename
            text = source.read_text()
            assert old in text
            source.write_text(text.replace(old, new, 1))
            for build, path, data in zip([paper, page], [pdf, html], previous, strict=True):
                answer = build()
                assert not answer["ok"] and key in answer["error"], answer.get("error")
                assert data == path.read_bytes()
            source.write_text(text)


def check_statements(binary, folder):
    original = (BOOK.parent / "yumark_theorem" / "main.yu").read_text()
    source, html = folder / "statements.yu", folder / "statements.html"
    source.write_text(original)
    with editor(binary, ["--html", source, html]) as build:
        assert build()["ok"]
        page = html.read_text()
        headings = re.findall(r"<strong id='(p\d+)'[^>]*>([^<]*)</strong>", page)
        assert [text for _, text in headings] == ["定義1", "補題2", "定理3"]
        links = re.findall(r"<a href='#(p\d+)'[^>]*>([^<]*)</a>", page)
        assert links == [headings[i] for i in (2, 1, 0, 1)]
        # Each proof owns one right-aligned mark, even across a display.
        # The 10 pt body uses a one-em minimum gap, supplied by glue.
        body = ET.fromstring(page[page.index("<body>"):page.index("</body>") + len("</body>")])
        starts = [s.attrib["data-source"] for s in body.iter("span") if s.text == "証明　"]
        assert len(set(starts)) == len(starts) == page.count("□") == 2
        ends = []
        for fill in body.findall("./p/span[@class='fill'][last()]"):
            style = dict(item.split(":", 1) for item in fill.attrib["style"].split(";") if item)
            assert style["float"] == "right" and style["margin-left"] == "10pt"
            [mark] = fill
            assert mark.text == "□" and "".join(fill.itertext()) == "□"
            ends.append(mark.attrib["data-source"])
        assert ends == starts
        for old, new, message in [
            ('theorem_ref("square")', 'lemma_ref("square")',
             'label "square" belongs to theorem, expected lemma'),
            ('ref="parity"', 'ref="odd"', 'duplicate label "odd"'),
            ('definition_ref("parity")', 'definition_ref("missing")', 'unknown label "missing"'),
        ]:
            source.write_text(original.replace(old, new))
            result = build()
            assert not result["ok"] and message in result["error"], result
            assert html.read_text() == page
    print("Shared statement numbers, typed references, proof marks and label errors OK")


def check_lists(binary, folder):
    source, html, pdf = (folder / f"list.{ext}" for ext in ("yu", "html", "pdf"))
    original = (BOOK.parent / "yumark_structure" / "main.yu").read_text()
    flow = ["--map", "--flow", source, pdf, *fonts()]
    web = ["--html", source, html]
    with editor(binary, flow) as paper, editor(binary, web) as page:
        for start in (9, 99, 8, 9):
            revision = original.replace("9. ", f"{start}. ")
            if start == 8:
                revision = revision.replace("  角", "\t角").replace("\n", "\r\n")
            raw = revision.encode()
            source.write_bytes(raw)
            result, browser = paper(), page()
            for answer in (result, browser):
                assert answer["ok"], answer.get("error")
            cold = folder / "cold-list.pdf"
            mapping = subprocess.check_output([binary, *flow[:3], cold, *flow[4:]], timeout=30)
            assert pdf.read_bytes() == cold.read_bytes()
            assert result["map"] == json.loads(mapping)
            start_byte = raw.index("角".encode())
            assert any(e["kind"] == "literal" and e["source"] == dict(start=start_byte, end=start_byte + 3)
                       for e in result["map"]["entries"])
            subprocess.run([binary, *web[:2], cold.with_suffix(".html")], check=True, timeout=30)
            assert html.read_bytes() == cold.with_suffix(".html").read_bytes()
            text = html.read_text().replace("<br>", "<br/>")
            body = ET.fromstring(text[text.index("<body>"):text.index("</body>") + len("</body>")])
            assert len(body.findall("./ul/li/p/br")) == 1
            ordered, reset = body.findall("ol")
            assert ordered.attrib["start"] == str(start)
            assert [el.attrib["data-marker"] for el in ordered] == [f"{start}.", f"{start+1}."]
            assert len(ordered.findall("./li/ul/li")) == 2
            assert [el.attrib["data-marker"] for el in reset] == ["1.", "2."]
            [sheet] = PdfReader(pdf).pages
            printed = "".join(sheet.extract_text().split())
            assert f"{start}.九回目" in printed and f"{start+1}.十回目" in printed
            assert "第1.1.1節" in printed
    print("Nested lists, changing marker widths and section references match cold PDF and HTML")


def check_heading_depth(binary, folder):
    source, html, pdf = (folder / f"depth.{ext}" for ext in ("yu", "html", "pdf"))
    source.write_text(r"""use std::mark::format::*
use std::mark::article::*
write_article manuscript::get()

...

\contents()

\detail::fine;を参照。

#:opening 最初
\embed mod detail
## 戻る
###:again 次の小節
説明。

#:closing 最後
結論。
""")
    (folder / "detail.yu").write_text("""emit manuscript::get()

...

###:jump 飛び
## 無名
##:fine 詳細
#######:deep 深い見出し
本文。
""")
    subprocess.run([binary, "--html", source, html], check=True, timeout=30)
    subprocess.run([binary, "--flow", source, pdf, *fonts()], check=True, timeout=30)
    text = html.read_text()
    body = ET.fromstring(text[text.index("<body>"):text.index("</body>") + len("</body>")])
    headings = [el for el in body if el.tag.startswith("h")]
    assert [(el.tag, el[0].text) for el in headings] == [
        ("h1", "1　最初"), ("h3", "1.0.1　飛び"), ("h2", "1.1　無名"),
        ("h2", "1.2　詳細"), ("h6", "1.2.0.0.0.0.1　深い見出し"),
        ("h2", "1.3　戻る"), ("h3", "1.3.1　次の小節"), ("h1", "2　最後"),
    ]
    assert headings[3][0].attrib["data-file"] == "detail.yu"
    named = [el[0] for el in headings if "id" in el[0].attrib]
    assert len(named) == 6
    outline = list(body)[:len(named)]
    insets = [10, 30, 20, 70, 30, 10]
    for row, title, indent in zip(outline, named, insets, strict=True):
        assert f"text-indent:{indent}pt" in row.attrib["style"]
        assert row[0].text == title.text and row[0].attrib["href"] == "#" + title.attrib["id"]
    ref = body[len(named)][0]
    assert ref.text == "第1.2節" and ref.attrib["href"] == outline[2][0].attrib["href"]
    [page] = PdfReader(pdf).pages
    links = [a.get_object() for a in page["/Annots"]]
    assert len(links) == 2*len(named) + 1
    left = float(links[0]["/Rect"][0]) - insets[0]
    for i, indent in enumerate(insets):
        entry, number = links[2*i:2*i+2]
        assert abs(float(entry["/Rect"][0]) - left - indent) < 0.02
        assert entry["/Dest"] == number["/Dest"]
    assert links[-1]["/Dest"] == links[4]["/Dest"]
    print("Nested headings, embedded chapter, skipped levels, outline indentation and links OK")


def check_composed_title(binary, folder):
    # An outline repeats inline math and links, without replaying the block
    # renderer or advancing counters. Both display notes must remain unique.
    source = folder / "title.yu"
    pdf, html = folder / "title.pdf", folder / "title.html"
    source.write_text(r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(manuscript::get())

...

\contents(depth=2, ())

\section_title(numbered=true, ref="area")[Area $x^2$ and \link("https://example.org/area")[bounds]]

$$limits(integral)_0^1 x = 1/2$$

$$overbrace(x+x, text=2 x) = underbrace(2 x, text=x+x)$$
""")
    subprocess.run([binary, "--flow", source, pdf, *fonts()], check=True, timeout=60)
    [page] = PdfReader(pdf).pages
    text = "".join(page.extract_text().split())
    assert text.count("1.Area𝑥2andbounds") == 2, text
    assert all(text.count(symbol) == 1 for symbol in "∫⏞⏟"), text
    actions = [a.get_object().get("/A") for a in page["/Annots"]]
    assert [a["/URI"] for a in actions if a] == ["https://example.org/area"] * 2

    subprocess.run([binary, "--html", source, html], check=True, timeout=60)
    data = html.read_text()
    assert data.count("<msup><mi>x</mi><mn>2</mn></msup>") == 2
    assert data.count("movablelimits='true'>∫</mo>") == 1


def check_contents(binary, folder):
    source = folder / "contents.yu"
    pdf, cold, html = (folder / name for name in ("contents.pdf", "cold.pdf", "contents.html"))
    header = (BOOK / "main.yu").read_text().split("\n...\n")[0] + "\n...\n"
    faces = fonts()

    def fresh(text):
        source.write_text(header + text)
        raw = subprocess.check_output([binary, "--map", "--flow", source, cold, *faces], timeout=30)
        return cold.read_bytes(), json.loads(raw)

    def browser(text, command):
        source.write_text(header + text)
        subprocess.run([binary, "--html", source, html], check=True, timeout=30)
        page = html.read_text()
        data = source.read_bytes()
        spans = re.findall(r" data-source='(\d+):(\d+)'", page)
        assert [data[int(a):int(b)].decode() for a, b in spans] == [command, r"\h()"]
        [target] = re.findall(r"<a href='#([^']+)'[^>]*>長い見出しの題名はここまで</a>", page)
        assert f"<strong id='{target}'" in page
        return re.sub(r" data-source='\d+:\d+'", "", page)

    # The general-purpose writer does not opt in to the article layout.
    source.write_text("use std::yumark::format::*\nuse std::yumark::typeset::*\n"
                      "output (manuscript::get())\n...\n素の出力\n")
    subprocess.run([binary, "--html", source, html], check=True, timeout=30)
    assert "素の出力" in html.read_text()
    subprocess.run([binary, "--flow", source, cold, *faces], check=True, timeout=30)
    assert "素の出力" in "".join(PdfReader(cold).pages[0].extract_text().split())

    # Page defaults belong to the class even when no outline is present.
    body = "#:a 見出し\n\n本文。"
    assert fresh(body)[0] == fresh("\\begin_body()\n\n" + body)[0]
    assert fresh("\\contents()\n\n" + body)[0] == fresh("\\contents(())\n\n" + body)[0]
    explicit = r'\contents(page_number_sample="888", ())'
    chained = r'\contents(page_number_sample="888")()'
    fixed_pdf = fresh('\\outline("888")\n\n' + body)[0]
    for command in [explicit, chained]:
        assert fresh(command + "\n\n" + body)[0] == fixed_pdf

    # With one digit both rows fit. Widening for 99 wraps the outline,
    # moving its target to 100 and forcing a second growth. Rewind afterwards.
    # Pad the first folio so the command byte ranges stay constant across edits.
    def book(first, command=r"\contents()"):
        return r'''\my g = a4 {lines:3,} 16 1;
\my setup_page () = page_setup {area:measure_grid g,first:FIRST,position:"none"} (stock g {});
\setup_page()

CONTENTS

\my h () = paragraph (section "sec" "長い見出しの題名はここまで") (para {align:"left",indent:0,before:12});
\h()
'''.replace("FIRST", f"{first:2}").replace("CONTENTS", command)

    with editor(binary, ["--map", "--flow", source, pdf, *faces]) as build:
        for edit, (first, number) in enumerate([(1, 1), (99, 100), (98, 99), (1, 1)]):
            text = book(first)
            source.write_text(header + text)
            result = build()
            assert result["ok"], result.get("error")
            if edit:
                assert result["reused_paragraphs"] == 2, result["reused_paragraphs"]
            assert (pdf.read_bytes(), result["map"]) == fresh(text)
            pages = PdfReader(pdf).pages
            assert len(pages) == number - first + 1
            assert "".join(pages[0].extract_text().split()).startswith(f"長い見出しの題名はここまで{number}")
            targets = [ref.get_object()["/Dest"][0].idnum for ref in pages[0]["/Annots"]]
            assert targets == [pages[-1].indirect_reference.idnum] * 2
            # Explicitly reserving exactly the final number gives the
            # same painted page and hit areas, even in a proportional face.
            if first != 1:
                fixed = explicit.replace("888", str(number))
                assert pdf.read_bytes() == fresh(book(first, fixed))[0]
        previous = pdf.read_bytes()
        narrow = book(99, explicit.replace("888", "99"))
        source.write_text(header + narrow)
        failure = build()
        assert not failure["ok"] and all(word in failure["error"] for word in
                                        ["source bytes", "sec", "page 100 requires", "reserved"])
        assert pdf.read_bytes() == previous
        assert browser(narrow, explicit.replace("888", "99")) == browser(book(99), r"\contents()")
    print("Article defaults, unit calls, 99 to 100 reflow, cache reset and explicit widths OK")


def compare(before, after, folder, both_reuse=False, pairs=3):
    method = folder / "method.yu"
    inputs = [text for _, text, _, _ in revisions(method)][:2]
    outputs = [folder / name for name in ("before.pdf", "after.pdf")]
    command = ["--timings", "--map", "--flow", folder / "main.yu"]
    faces = fonts()
    started = time.monotonic()
    with tempfile.TemporaryFile("w+") as left, tempfile.TemporaryFile("w+") as right:
        with editor(before, [*command, outputs[0], *faces], left) as baseline, \
                editor(after, [*command, outputs[1], *faces], right) as candidate:
            for i in range(pairs + 1):
                method.write_text(inputs[i % 2])
                results = [None, None]
                for j in ([0, 1] if i % 2 == 0 else [1, 0]):
                    answer = (baseline, candidate)[j]()
                    assert answer["ok"] and answer["reused"] == ((both_reuse or j == 1) and i > 0)
                    results[j] = answer["map"]
                assert results[0] == results[1]
                assert outputs[0].read_bytes() == outputs[1].read_bytes()
        for log in [left, right]:
            log.seek(0)
            rows = list(timings(log.read()))
            assert len(rows) == pairs + 1
            for stage in ["compile", "execute", "total"]:
                values = [(sum(r.values()) if stage == "total" else r[stage]) / 1e6 for r in rows[1:]]
                print(stage, values, "median", statistics.median(values), "range", min(values), max(values))
    print("elapsed seconds", time.monotonic() - started)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    baseline = parser.add_mutually_exclusive_group()
    baseline.add_argument("--reuse-before", type=Path, help="compare two versions with rebinding")
    parser.add_argument("--pairs", type=int, choices=[3, 5], default=3)
    baseline.add_argument("--before", type=Path, help="measure against the version without rebinding")
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for source in BOOK.glob("*.yu"):
            shutil.copyfile(source, folder / source.name)
        if opts.before or opts.reuse_before:
            compare(opts.before or opts.reuse_before, opts.binary, folder, bool(opts.reuse_before), opts.pairs)
        else:
            check_statements(opts.binary, folder)
            check_heading_depth(opts.binary, folder)
            check_lists(opts.binary, folder)
            check_composed_title(opts.binary, folder)
            check_contents(opts.binary, folder)
            check(opts.binary, folder)
