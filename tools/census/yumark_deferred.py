"""Exercise the actual VM, Japanese fonts, pagination and PDF/HTML outputs."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from pypdf import PdfReader
from yumark_article_chapters import BOOK, editor, fonts

HEADER = """use std::yumark::format::*
use std::yumark::typeset::*
use std::yumark::article::*

my grid = a4 {lines:2,} 8 1
my base = body_style grid 0
my paper_setup = with_style (page_setup {area:measure_grid grid,first:99,position:"none"} (stock grid {})) base
output_with_defaults (manuscript::get()) base article_block (just paper_setup)
...
"""


def pages(pdf):
    return ["".join(p.extract_text().split()) for p in PdfReader(pdf).pages]


def check(binary, folder):
    source = folder / "main.yu"
    pdf, html, cold = (folder / name for name in ("out.pdf", "out.html", "fresh.pdf"))
    sample = (BOOK.parent / "yumark_defer" / "main.yu").read_text()
    source.write_text(sample)
    subprocess.run([binary, "--html", source, html], check=True)
    page = html.read_text()
    assert "次の補題" in page and "本文の字幅" in page and "10000" not in page
    faces = fonts()
    with editor(binary, ["--map", "--flow", source, pdf, *faces]) as build:
        def ok(text, expected=None):
            source.write_text(text)
            result = build()
            assert result["ok"], result
            actual = pages(pdf)
            if expected is not None:
                assert actual == expected, actual
            return result["map"]

        def reject(text, *messages):
            before = pdf.read_bytes()
            source.write_text(HEADER + text)
            result = build()
            assert not result["ok"] and all(m in result["error"] for m in messages), result
            assert pdf.read_bytes() == before

        ok(sample)
        [paper] = pages(pdf)
        assert "補題1（1ページ）" in paper and "10000" in paper and "1/1" in paper, paper
        styled = sample.split("write_article")[0] + r"""write_article (manuscript::get())
...
\title: 幅は\defer(em)

本文は\defer(em)
"""
        ok(styled)
        [paper] = pages(pdf)
        assert "幅は19000" in paper and "本文は10000" in paper, paper

        # The first paragraph grows from one to two lines. Its successor
        # must read the new page. Logical folios start at 99.
        wide = r'あいうえお\defer(\() -> "かきくけこ")'
        narrow = r'あいうえお\defer(sample="かきくけこ",\() -> "八")'
        tail = r'\defer(\() -> (layout::here()).show + ":" + (layout::pages()).show)'
        text = HEADER + wide + "\n\n" + tail
        expected = ["あいうえおかきくけこ", "100:2"]
        # The slash descends below the frame's 120/1000 em allowance.
        # Compare the vertical extent to a paragraph of ordinary text.
        ok(HEADER + "あいうえお八\n\n99/1", ["あいうえお八", "99/1"])
        ok(HEADER + 'あいうえお八\n\n' + r'\defer(\() -> "99/1")',
           ["あいうえお八", "99/1"])
        saved = ok(text, expected)
        ok(HEADER + narrow + "\n\n" + tail, ["あいうえお八99:1"])
        ok(HEADER + r'前\defer(sample="",\() -> "間")\defer(\() -> "")後', ["前間後"])
        reject(r'\defer(\() -> layout::reference "missing")', "source bytes", "unknown label", "missing")
        reject(r'\defer(\() -> "a\nb")', "single line")
        # A repeated answer in the first paragraph alone is harmless
        # while the second is still moving. All boxes read the same cut.
        flip = r'あいうえお\defer(\() -> if layout::pages() == 1: "かきくけこ" else: "八")'
        ok(HEADER + flip + "\n\n" + wide, ["あいうえお八", "あいうえおかきくけこ"])
        reject(flip + "\n\nさしすせそ", "layout oscillation", "period 2", "source bytes",
               "layout::pages() = 1", "layout::pages() = 2", "かきくけこ", "八")
        first = flip.replace("== 1", "== 3")
        first = first.replace('"かきくけこ" else: "八"', '"八" else: "かきくけこ"')
        last = flip.replace("== 1", "== 2")
        reject("\n\n".join([first, first, last, last]), "period 3", "layout::pages()")
        restored = ok(text, expected)
        raw = subprocess.check_output([binary, "--map", "--flow", source, cold, *faces])
        assert restored == saved == json.loads(raw) and pdf.read_bytes() == cold.read_bytes()
    print("Deferred boxes, logical folios, growth/shrinkage, periods 2 and 3, recovery OK")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(sys.argv[1], Path(folder))
