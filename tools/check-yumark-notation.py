"""Check a TeX import on the native editor, HTML, PDF and LaTeX renderers.

Put yulang, math_pdf and yumark_canvas on PATH. YUMARK_FONTS must include
Latin Modern Math, both Harano Aji faces and STIX Two Math.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from census.yumark_editor import editor


TEX = r"""\documentclass{article}
\newcommand{\Class}{\mathscr{L}}
\begin{document}
\section{Notation}

$\mathcal{L}\,\Class$ and $\mathfrak{g}+\mathbf{x}$, $\boldsymbol{\alpha}$.

\[
\hat{x}\quad\widehat{x+y}\quad\widetilde{x+y}\quad\bar x
\]

\[
\bigl\langle \dfrac12 \bigr\rangle + \lfloor \frac12 \rfloor
\]

$ab$ and $a\,b$.
\end{document}
"""


def check_punctuation(folder):
    # Measure actual advances, independent of the font's glyph side bearings.
    source = folder / "punctuation.yu"
    source.write_text(r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::ams::math::*

article(size=12, manuscript::get())

...

$f$ $:$ $mid$ $X$

$f:X$ and $f : X$ and $f mid X$.

$U_(1:k)$ and $U_(1=k)$ and $p:=1$.
""", encoding="utf-8")
    target = folder / "punctuation.html"
    subprocess.run(["math_pdf", "--html", source, target], cwd=folder, check=True)
    page = target.read_text(encoding="utf-8")
    runs = re.findall(r"<svg [^>]*viewBox='0 -?\d+ (\d+) [^>]*>(.*?)</svg>", page, re.S)
    assert len(runs) == 10
    f, colon, mid, x = [int(width) for width, _ in runs[:4]]

    def positions(i):
        return [int(pos) for pos in re.findall(r"translate\((-?\d+) ", runs[i][1])]

    for i, width, before, after in [(4, colon, 111, 333), (5, colon, 111, 333), (6, mid, 278, 278)]:
        assert positions(i) == [0, f + before, f + before + width + after]
        assert int(runs[i][0]) == positions(i)[2] + x
    assert positions(7)[:3] == positions(8)[:3]  # neither script has a leading skip
    assert "<mo>∣</mo>" in page and "<mo>≔</mo>" in page


def check(folder):
    canvas = Path(shutil.which("yumark_canvas"))
    request = {"source": TEX, "path": "input.tex", "draft_path": "main.yu"}
    result = subprocess.check_output([canvas, "--tex-document"], cwd=folder,
                                     input=json.dumps(request).encode())
    data = json.loads(result)["map"]
    src = data["draft"]["source"]
    formulas = data["math"]["formulas"]
    assert len(formulas) == 7 and all("reason" not in f for f in formulas)
    assert any("automatic delimiter size" in i.get("review", []) for i in data["items"])
    main = folder / "main.yu"
    main.write_text(src, encoding="utf-8")

    def render(*args, fonts=None):
        env = os.environ.copy()
        if fonts is not None:
            env["YUMARK_FONTS"] = str(fonts)
        return subprocess.run(args, check=True, cwd=folder, env=env, capture_output=True)

    render("yulang", main.name, "-o", "main.pdf")
    pdf = (folder / "main.pdf").read_bytes()
    assert b"STIXTwoMath-Regular" in pdf and b"LatinModernMath-Regular" in pdf
    with editor(canvas, folder) as send:
        build = send("build", 1, english=False, changes={main.name: src})
        assert "error" not in build, build
        view = send("view", 1, first=0, end=1)
        assert any(key >> 16 == 0x7fff and path for key, path in view["paths"])
        assert send("pdf", 1) == pdf

    render("math_pdf", "--html", main.name, "main.html")
    page = (folder / "main.html").read_text(encoding="utf-8")
    widths = re.findall(r"<svg [^>]*viewBox='0 -?\d+ (\d+) ", page)
    assert len(widths) == len(formulas) and int(widths[-1]) - int(widths[-2]) == 167
    assert "<mi>ℒ</mi>" in page and "<mi mathvariant='script'>L</mi>" in page
    assert page.count("class='wide' stretchy='true'") == 2

    # Missing companion affects one formula only, even in a batch.
    fonts = folder / "single"
    fonts.mkdir()
    shutil.copy(Path(os.environ["YUMARK_FONTS"]) / "latinmodern-math.otf", fonts)
    log = render("math_pdf", "--html", main.name, "single.html", fonts=fonts)
    assert b"scr requires STIXTwoMath-Regular.otf" in log.stderr
    fallback = (folder / "single.html").read_text(encoding="utf-8")
    assert fallback.count("<svg ") == 6 and fallback.count("<math ") == 7

    # The importer calls article(...) now. A missed substitution writes a
    # binary PDF even when the output path ends in .tex.
    entry = "article(manuscript::get())"
    assert src.count(entry) == 1, "Review the imported article entry point"
    main.write_text(src.replace(entry, "use std::mark::latex::*\nwrite_latex manuscript::get()"),
                    encoding="utf-8")
    render("yulang", main.name, "-o", "out.tex")
    tex = (folder / "out.tex").read_text(encoding="utf-8")
    for fragment in (r"\usepackage{mathrsfs}", r"\mathcal{L}", r"\mathscr{L}",
                     r"\mathfrak{g}", r"\mathbf{x}", r"\boldsymbol{\alpha}",
                     r"\widehat{x + y}", r"\widetilde{x + y}", r"\bar{x}", r"a \, b"):
        assert fragment in tex, fragment


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
        check_punctuation(Path(tmp))
    print("Alphabet, accents, spacing, preview PDF, SVG fallback and TeX OK")
