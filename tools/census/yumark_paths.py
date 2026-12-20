"""Check display and block spacing in the lattice path paper and article classes."""
import argparse
from itertools import combinations
from pathlib import Path
from subprocess import PIPE, check_output, run
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from pypdf import PdfReader, PdfWriter

from yumark_article import SYMBOLS, chars

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / "examples/yumark_paths/main.yu"
TEX = ROOT / "notes/verification/yumark-paths/paths.tex"


def font(name):
    return check_output(["kpsewhich", name + ".otf"], text=True).strip()


def render_pdf(binary, source, pdf):
    run([binary, "--flow", source, pdf, SYMBOLS, font("STIXTwoMath-Regular"),
         font("HaranoAjiMincho-Regular"), "--body", font("HaranoAjiGothic-Medium")],
        check=True, timeout=60)


def render(binary, source, pdf, html):
    render_pdf(binary, source, pdf)
    run([binary, "--html", source, html], check=True, timeout=60)
    return html.read_text()


def close(x, y):
    assert abs(x - y) < .01, (x, y)


def uneven_rows(binary, work):
    # First row short, last right cell omitted. Neither an intertext nor the
    # ordinary cells of a nested matrix should affect the column count.
    test = work / "pairs.yu"
    test.write_text(PAPER.read_text().split("\n...\n")[0] + r"""
...

$$
a + b &= 3 \label:one \
\intertext("Next") \
a &= 1 & b &= 2 & c &= 3 \label:two \
  &= 1 &   &= 2 & c \label:three
$$

$$:system
x &= mat(1,2;3,4) & y &= 3 \
  &= mat(2,1;4,3)
$$

\one; \two; \three; \system;
""")
    pdf = work / "pairs.pdf"
    page = render(binary, test, pdf, work / "pairs.html")
    assert "class='equations' style='--pairs:3'" in page
    assert "class='steps' style='--pairs:2'" in page
    assert page.count("class='tag'") == 4 and page.count("<mtable") == 2
    assert page.index("(1)</span>") < page.index("class='intertext'") < page.index("(2)</span>")
    links = PdfReader(pdf).pages[0]["/Annots"]
    y = [link.get_object()["/Dest"][3] for link in links]
    assert len(y) == 4 and all(a > b for a, b in zip(y, y[1:])), y

    tree = ET.fromstring(check_output(["mutool", "draw", "-q", "-F", "stext", pdf]))
    glyphs = [(g.get("c"), float(g.get("x")), float(g.get("quad").split()[2]))
              for g in tree.iter("char") if not g.get("c").isspace()]
    text = "".join(c for c, _, _ in glyphs)
    assert all(text.count(f"({i})") == 2 for i in range(1, 5)), text
    a, b, c, d, e, f, x, y, z = [x for ch, x, _ in glyphs if ch == "="]
    assert a < c < d and x < y
    for left, right in [(a, b), (a, e), (c, f), (x, z)]:
        close(left, right)
    start = text.index("𝑎=1𝑏=2𝑐=3")
    for i in (start + 3, start + 6):
        close(glyphs[i][1] - glyphs[i-1][2], 20)  # 2 em at 10 bp
    close(glyphs[start+6][1], glyphs[text.index("=1=2𝑐")+4][1])


def display_spacing(binary, work):
    # A grouped derivation, independent rows, manual breaks and automatic
    # wrapping all have three short rows. Only the second can break pages.
    source = work / "spacing.yu"
    pdf = work / "spacing.pdf"
    body = r"""
...

前の文。

$$:group
a = 1 \
b = 2 \
c = 3
$$

後の文。

$$
a = 1 \
b = 2 \
c = 3
$$

次の文。

$$:
multline(a+1, +b+2, +c+3)
$$

次の文。

$$
a = LONG
$$

終わり。
""".replace("LONG", " + ".join(("abcdefghijklmnopqrstuvwxyz" * 2)[1:]))
    header = "use std::mark::format::*\nuse std::mark::typeset::*\n"
    for module, writer, leading in [
        ("article", "write_article manuscript::get()", 17),
        ("jlreq", "write_japanese(leading=19, manuscript::get())", 19),
        ("ams::article", "write_article manuscript::get()", 12),
        ("", "output manuscript::get()", None),
    ]:
        use = f"use std::mark::{module}::*\n" if module else ""
        source.write_text(header + use + writer + "\n" + body)
        render_pdf(binary, source, pdf)
        data = chars(pdf)
        ys = sorted({round(y, 3) for c, _, _, y in data if c in "+="})
        assert len(ys) == 12, (module, ys)
        if leading is None:
            # The low-level template still stacks the actual ink boxes.
            assert ys[1] - ys[0] < 15
            close(ys[4] - ys[3], 19)
            continue
        for i in range(0, 12, 3):
            close(ys[i+1] - ys[i], leading + 3)
            close(ys[i+2] - ys[i+1], leading + 3)
        before, after = [y for c, _, _, y in data if c in "後次"][:2]
        if module == "ams::article":
            # 12 TeX points between text baselines. A 12 bp display strut
            # has depth 3.6, followed by 1 bp of clearance and 8.4 of ascent.
            close(ys[3] - before, 12 * 72 / 72.27 + 9)
            close(after - ys[5], 3.6 + 1 + 8.4 + 7)
            continue
        close(ys[3] - before, leading + 9)
        # A text glyph extending below the grid may raise the minimum.
        assert leading + 6.99 <= after - ys[5] < leading + 8


def block_spacing(binary, work):
    source = work / "blocks.yu"
    pdf = work / "blocks.pdf"
    header = """use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::jlreq::{*, figure}
use std::mark::ams::theorem::*
use std::mark::table::*
use std::mark::bibliography::*

"""
    source.write_text(header + r"""my data() = grid [["甲"],["乙"]]
my line() = sketch 6000 1000 50 [(50,500,5950,500)]
my large() = with_size(grid [["大"],["小"]], 12)
my books() = bibliography [entry "a" "初版", entry "b" "再版"]
write_japanese(manuscript::get())

...

前の文。

#:first 見出し
続く文。

\table:one[題名]{\data()}

後の文。

\figure:plot[図題]{\line()}

次の文。

\theorem:claim{主張。}

\large()

#:second 二節
$$
a = b
$$

#:third 三節
\contents()

引用\bib("a")と\bib("b")。

#:last 文献
\books()
""")
    render_pdf(binary, source, pdf)
    data = chars(pdf)
    assert len(PdfReader(pdf).pages) == 1
    text = "".join(c for c, *_ in data)

    def y(label, *, last=False):
        at = text.rindex(label) if last else text.index(label)
        return data[at][3]

    close(y("見出し") - y("前の文"), 29)
    close(y("続く文") - y("見出し"), 23)
    close(y("甲") - y("続く文"), 24)
    # Harano Aji line metrics plus half an em at 9 and 12 bp.
    close(y("乙") - y("甲"), 1.937 * 9)
    close(y("小") - y("大"), 1.937 * 12)
    close(y("表1.1") - y("乙"), 19.374)
    close(y("後の文") - y("表1.1"), 26)
    close(y("次の文") - y("図1.1"), 26)
    close(y("定理1.1") - y("次の文"), 21)
    # Heading and display share their opening space in either order.
    close(y("=") - y("二節"), 26)
    assert 29 <= y("三節") - y("=") < 30
    close(y("見出し", last=True) - y("三節"), 23)
    close(y("二節", last=True) - y("見出し", last=True), 17)
    close(y("初版") - y("文献", last=True), 23)
    close(y("再版") - y("初版"), 17)

    # The second heading fits alone on the first page. It must travel
    # with the following paragraph and lose its opening space.
    source.write_text(header + """write_japanese(lines=5, manuscript::get())

...

#:left 左
甲。

#:right 右
丙。
""")
    render_pdf(binary, source, pdf)
    marks = {c: (page, y) for c, page, _, y in chars(pdf) if c in "左甲右丙"}
    assert [marks[c][0] for c in "左甲右丙"] == [0, 0, 1, 1]
    close(marks["左"][1], marks["右"][1])
    close(marks["甲"][1], marks["丙"][1])

    # The table stays on page 2. With the narrower AMS text block, the figure
    # moves to page 3, while both fit on the second Japanese page.
    for path, count, table, figure in [
        ("main.yu", 2, "各ページの行数と余白の二乗和", "余白の数え方による最適配置の違い"),
        ("en/main.yu", 3, "Line counts and costs", "Optimal breaks under the two rules"),
    ]:
        render_pdf(binary, ROOT / "examples/yumark_article" / path, pdf)
        pages = PdfReader(pdf).pages
        assert len(pages) == count, (path, len(pages))
        for index, caption in [(1, table), (count - 1, figure)]:
            text = "".join(pages[index].extract_text().split())
            assert caption.replace(" ", "") in text, (path, index + 1, caption)


def inspect(pdf):
    # Pick the three north steps directly, independently of the Yulang recursion.
    # Each north step precedes the remaining steps, less the three N-N pairs.
    areas = [sum(6 - i for i in north) - 3 for north in combinations(range(7), 3)]
    assert len(areas) == 35 and sum(areas) == 35 * 6
    assert sum((a - 6)**2 for a in areas) == 280
    counts = "".join(str(areas.count(i)) for i in range(13))
    data = chars(pdf)
    text = "".join(c for c, *_ in data)
    assert "0123456789101112本数" + counts in text
    assert text.count("(1.1)") == 3 and text.count("(2.1)") == 2
    assert "補題3.1" in "".join(c for c, p, _, y in data if p == 1 and y < 125)
    assert len(PdfReader(pdf).pages) == 2
    ends = [x for c, _, x, _ in data if c == "□"]
    assert len(ends) == 2
    for x in ends:
        close(x + 10, 595.276 / 2 + 210)
    # Select display signs only. The two sums also contain small i=1, j=1.
    signs = [(x, y) for c, _, x, y in data if c == "="]
    assert len(signs) == 20, signs
    blocks = {"mean, variance": [0, 1], "signs": [2, 5, 6],
              "second moment": [11, 12], "census": [13, 14, 15, 16]}
    for i, j in [(2, 5), (5, 6), (11, 12), (13, 15), (14, 16)]:
        close(signs[i][0], signs[j][0])
    for i, j in [(0, 1), (13, 14), (15, 16)]:
        close(signs[i][1], signs[j][1])
    for name, indices in blocks.items():
        print(pdf.name, name, [(round(signs[i][0], 3), round(signs[i][1], 3)) for i in indices])


def side_by_side(out):
    # Compare the original coordinates at 1:1 scale. Destinations belong
    # to the separate documents and are omitted from the comparison.
    book = PdfWriter()
    book.add_metadata({"/Title": "格子路の下の面積はどれだけ散らばるか　左 Yumark　右 LuaLaTeX"})
    left = PdfReader(out / "yumark.pdf")
    right = PdfReader(out / "latex.pdf")
    for a, b in zip(left.pages, right.pages, strict=True):
        width = float(a.mediabox.width)
        sheet = book.add_blank_page(width + float(b.mediabox.width),
                                    max(float(a.mediabox.height), float(b.mediabox.height)))
        for x, page in [(0, a), (width, b)]:
            page.pop("/Annots", None)
            sheet.merge_translated_page(page, x, 0)
    book.write(out / "compare.pdf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--latex", action="store_true")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    pdf = out / "yumark.pdf"
    with TemporaryDirectory() as work:
        uneven_rows(args.binary, Path(work))
        display_spacing(args.binary, Path(work))
        block_spacing(args.binary, Path(work))
    render(args.binary, PAPER, pdf, out / "article.html")
    inspect(pdf)
    reader = PdfReader(pdf)
    targets = [link.get_object()["/Dest"] for page in reader.pages for link in page["/Annots"]]
    assert [reader.get_page_number(dest[0].get_object()) for dest in targets] == [1, 0, 0, 1, 0, 1, 0]
    assert targets[4] == targets[6]  # Both chapters refer to (1.1).
    if args.latex:
        with TemporaryDirectory() as work:
            for _ in range(2):
                result = run(["lualatex", "-no-shell-escape", "-interaction=nonstopmode",
                              "-halt-on-error", TEX], cwd=work, stdout=PIPE, text=True, timeout=90)
                if result.returncode:
                    raise RuntimeError(result.stdout[-1500:])
            for issue in ("undefined references", "Missing character", "Overfull"):
                assert issue not in result.stdout, issue
            latex = out / "latex.pdf"
            latex.write_bytes((Path(work) / "paths.pdf").read_bytes())
        inspect(latex)
        side_by_side(out)


if __name__ == "__main__":
    main()
