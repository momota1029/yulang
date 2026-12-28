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


def compare(root, tool, em):
    source = root / "article.yu"
    source.write_text(YU.replace("@", str(em)).replace("BODY", TEXT), encoding="utf8")
    run(root, tool, source.name, "-o", "native.pdf")
    run(root, tool, source.name, "-o", "export.tex")
    exported = (root / "export.tex").read_text(encoding="utf8")
    assignment = r"\setlength{\emergencystretch}{" + str(em) + "em}"
    if assignment not in exported:
        raise ValueError(f"missing {assignment} in {exported}")
    # Build the comparison document from an independent source. Use a
    # different stem and start each case without a PDF or source map.
    (root / "original.tex").write_text(
        TEX.replace("@", str(em)).replace("BODY", TEXT), encoding="utf8")
    run(root, "uplatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode", "original.tex")
    run(root, "dvipdfmx", "-q", "original.dvi")
    tex = rows(root, "original.pdf")
    yu = rows(root, "native.pdf")
    if len(tex) != len(yu) or len(yu) != 3:
        raise ValueError((tex, yu))
    for (p, y, t), (q, z, s) in zip(tex, yu):
        # The automatic dash is drawn separately in Yumark so that
        # selecting both halves of a word preserves the original spelling.
        if p != q or abs(y - z) > 0.12 or t.removesuffix("-") != s:
            raise ValueError((tex, yu))
    if "".join(row[2] for row in yu) != TEXT:
        raise ValueError("hyphenation changed the source text")
    return tex[0][2]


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
    print("jsarticle mixed lines and emergency stretch OK")


if __name__ == "__main__":
    main()
