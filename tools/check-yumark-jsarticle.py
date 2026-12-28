#!/usr/bin/env python3
"""Check mixed Japanese and English lines against upLaTeX, without a guide.

Needs upLaTeX, dvipdfmx and mutool. Set YULANG to the binary to test
and YUMARK_FONTS to the directory containing the preview fonts.
"""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unicodedata
import xml.etree.ElementTree as ET

TEXT = ("例127。ある条件のもとでこの空間のhomeomorphismとdiffeomorphismを"
        "区別できる。以下に具体例を挙げる。")

TEX = r"""\documentclass[uplatex,dvipdfmx,10pt,a4paper]{jsarticle}
\usepackage[left=25mm,right=102mm,top=25mm,bottom=25mm]{geometry}
\setlength{\emergencystretch}{@em}
\begin{document}
BODY
\end{document}
"""

YU = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(margin=25, width=83, emergency_stretch=@, manuscript::get())
...
BODY
"""


def run(root, *args):
    p = subprocess.run(args, cwd=root, capture_output=True, timeout=90)
    if p.returncode:
        raise RuntimeError(f"{args} failed\n{(p.stdout + p.stderr)[-1600:].decode(errors='replace')}")
    return p.stdout


def rows(root, pdf):
    text = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", pdf)
    items = []
    for page, group in enumerate(ET.fromstring(text).iter("page")):
        for ch in group.iter("char"):
            x, y = float(ch.get("x")), float(ch.get("y"))
            glyph = unicodedata.normalize("NFKC", ch.get("c"))
            if not glyph.isspace() and y < 770:
                items.append((page, y, x, glyph))
    result = []
    # MuPDF can assign the final letter of an expanded ligature the
    # same x as the next glyph. Preserve their order on a coordinate tie.
    for page, y, x, ch in sorted(items, key=lambda item: item[:3]):
        if not result or page != result[-1][0] or y - result[-1][1] > 0.3:
            result.append((page, y, []))
        result[-1][2].append((x, ch))
    return [(page, y, "".join(ch for _, ch in sorted(chars, key=lambda item: item[0])))
            for page, y, chars in result]


def typeset(root, tool, manuscript, original):
    source = root / "article.yu"
    source.write_text(manuscript, encoding="utf8")
    run(root, tool, source.name, "-o", "native.pdf")
    run(root, tool, source.name, "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    # Build the comparison document from an independent source. Use a
    # different stem and start each case without a PDF or source map.
    (root / "original.tex").write_text(original, encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, "dvipdfmx", "-q", "original.dvi")
    tex = rows(root, "original.pdf")
    yu = rows(root, "native.pdf")
    if len(tex) != len(yu):
        raise ValueError((tex, yu))
    for (p, y, t), (q, z, s) in zip(tex, yu):
        # The automatic dash is drawn separately in Yumark so that
        # selecting both halves of a word preserves the original spelling.
        if p != q or abs(y - z) > 0.12 or t.removesuffix("-") != s:
            raise ValueError((tex, yu))
    return tex, yu, exported


def compare(root, tool, em):
    tex, yu, exported = typeset(root, tool, YU.replace("@", str(em)).replace("BODY", TEXT),
                               TEX.replace("@", str(em)).replace("BODY", TEXT))
    assignment = r"\setlength{\emergencystretch}{" + str(em) + "em}"
    if assignment not in exported:
        raise ValueError(f"missing {assignment} in {exported}")
    if len(yu) != 3 or "".join(row[2] for row in yu) != TEXT:
        raise ValueError("hyphenation changed the source text")
    return tex[0][2]


def check_pages(root, tool, setting, penalty, first_page):
    # The ninth line ends with a discretionary. Its club penalty of
    # 150 makes 9850 the exact threshold at this page boundary.
    body = "\n\n".join([f"第{i}段落。" for i in range(1, 9)] + [TEXT])
    source = YU.replace("@", "2").replace("BODY", body)
    source = source.replace("width=83,", f'width=83, height=50.2, folio="none", {setting}')
    original = TEX.replace("@", "2").replace("BODY", body).replace("bottom=25mm", "height=50.2mm")
    original = original.replace(r"\begin{document}", rf"""\brokenpenalty={penalty}
\begin{{document}}
\pagestyle{{empty}}""")
    tex, yu, exported = typeset(root, tool, source, original)
    if (len(yu) != 11 or [p for p, _, _ in yu] != [0]*first_page + [1]*(11-first_page)
            or not tex[8][2].endswith("homeomor-") or not tex[9][2].startswith("phism")
            or "".join(s for _, _, s in yu) != body.replace("\n", "")
            or rf"\brokenpenalty={penalty}" not in exported):
        raise ValueError((setting, tex, yu, exported))


def main():
    tool = shutil.which(os.environ.get("YULANG", "yulang"))
    if not tool:
        raise ValueError("set YULANG to the Yuami executable")
    first = []
    for em in (0, 2):
        with TemporaryDirectory() as folder:
            first.append(compare(Path(folder), str(Path(tool).resolve()), em))
    if not first[0].endswith("homeomorphism") or not first[1].endswith("homeomor-"):
        raise ValueError(f"expected a different break at 2em, saw {first}")
    for setting, cost, count in [("", 10000, 8), ("hyphen_pages=true,", 0, 9),
                                 ("broken_penalty=9849,", 9849, 9),
                                 ("broken_penalty=9850,", 9850, 8)]:
        with TemporaryDirectory() as folder:
            check_pages(Path(folder), str(Path(tool).resolve()), setting, cost, count)
    print("jsarticle mixed lines, emergency stretch and hyphenated page breaks OK")


if __name__ == "__main__":
    main()
