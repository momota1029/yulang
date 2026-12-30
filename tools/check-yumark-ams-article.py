#!/usr/bin/env python3
"""Compare the first page of a 10 pt amsart and a Yumark AMS article.

Run with pdflatex, mutool and yulang on PATH and YUMARK_FONTS configured
for Latin Modern. Coordinates are PDF bp from the top left of the page.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unicodedata
import xml.etree.ElementTree as ET


TEX = r"""\documentclass[10pt]{amsart}
\pdfpagewidth=\paperwidth
\pdfpageheight=\paperheight
\title{Notes on intervals}
\author{Temi Narita}
\begin{document}
\begin{abstract}
We describe a map between two intervals.
\end{abstract}
\maketitle
\section{Introduction}
The first line starts here.

The second paragraph starts here.
\end{document}
"""

YUMARK = r"""use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::*
write_article manuscript::get()

...

\title: Notes on intervals
\author: Temi Narita
\abstract: We describe a map between two intervals.

# Introduction

The first line starts here.

The second paragraph starts here.
"""

# Measure a centered line at its midpoint, an indented one at its origin.
LINES = [
    ("title", "Notes on intervals", "center"),
    ("author", "Temi Narita", "center"),
    ("abstract", "Abstract. We describe a map between two intervals.", "left"),
    ("section", "1. Introduction", "center"),
    ("first paragraph", "The first line starts here.", "left"),
    ("second paragraph", "The second paragraph starts here.", "left"),
    ("folio", "1", "center"),
]
TOLERANCE = 1.0


def normalized(text):
    # Fonts may encode ligatures and small capitals as distinct characters.
    small_caps = str.maketrans("ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘꞯʀꜱᴛᴜᴠᴡʏᴢ",
                               "abcdefghijklmnopqrstuvwyz")
    plain = unicodedata.normalize("NFKC", text).casefold().translate(small_caps)
    return "".join(plain.split())


def run(root, *args, env=None):
    result = subprocess.run(args, cwd=root, capture_output=True, timeout=60, env=env)
    if result.returncode:
        log = (result.stdout + result.stderr).decode(errors="replace")
        raise RuntimeError(f"{args} failed\n{log}")
    return result.stdout


def positions(root, filename):
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", filename)
    pages = ET.fromstring(xml).findall("page")
    if len(pages) != 1:
        raise ValueError(f"{filename} has {len(pages)} pages, expected one")
    page = pages[0]
    size = tuple(float(page.get(key)) for key in ("width", "height"))
    if size != (612, 792):
        raise ValueError(f"{filename} has page size {size}, expected US Letter")

    # MuPDF can split a line at a font change. Reassemble by glyph baseline.
    rows = []
    for char in sorted(page.iter("char"), key=lambda ch: float(ch.get("y"))):
        if char.get("c").isspace():
            continue
        y = float(char.get("y"))
        if not rows or y - rows[-1][0] > 0.1:
            rows.append((y, []))
        rows[-1][1].append(char)
    found = {}
    for y, chars in rows:
        # MuPDF emits the continuation of a ligature at its right edge
        # with zero advance. Keep it with the base even if a following
        # glyph starts slightly to the left of that edge.
        clusters = []
        for ch in chars:
            box = ch.get("quad").split()
            if clusters and float(box[0]) == float(box[2]):
                clusters[-1].append(ch)
            else:
                clusters.append([ch])
        clusters.sort(key=lambda group: float(group[0].get("x")))
        chars = [ch for group in clusters for ch in group]
        text = "".join(ch.get("c") for ch in chars)
        left = float(chars[0].get("x"))
        right = float(chars[-1].get("quad").split()[2])
        key = normalized(text)
        if key in found:
            raise ValueError(f"{filename} has duplicate line {text!r}")
        found[key] = (left, right, y)

    positions = {}
    for name, text, anchor in LINES:
        key = normalized(text)
        if key not in found:
            raise ValueError(f"{filename} lacks {text!r}, found {list(found)}")
        left, right, y = found[key]
        x = (left + right) / 2 if anchor == "center" else left
        positions[name] = (x, y)
    faces = {font.get("name").split("+")[-1] for font in page.iter("font")}
    return positions, faces


def check(root):
    (root / "ref.tex").write_bytes(TEX.encode())
    (root / "article.yu").write_bytes(YUMARK.encode())
    run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode",
        "-halt-on-error", "ref.tex")
    run(root, "yulang", "article.yu", "-o", "article.pdf")
    expected, _ = positions(root, "ref.pdf")
    actual, faces = positions(root, "article.pdf")
    missing = {"LMRoman10-Regular", "LMRoman10-Bold", "LMRoman8-Regular",
               "LMRomanCaps10-Regular", "LMRoman7-Regular"} - faces
    if missing:
        raise ValueError(f"Missing Latin Modern faces {sorted(missing)}")
    errors = []
    print("Line             Anchor   AMS x    AMS y     Yu x     Yu y       dx       dy  (bp)")
    for name, _, anchor in LINES:
        x, y = expected[name]
        u, v = actual[name]
        dx, dy = u - x, v - y
        print(f"{name:16} {anchor:6} {x:8.3f} {y:8.3f} {u:8.3f} {v:8.3f} {dx:8.3f} {dy:8.3f}")
        if max(abs(dx), abs(dy)) > TOLERANCE:
            errors.append(name)
    if errors:
        raise SystemExit(f"Over {TOLERANCE} bp from amsart for {', '.join(errors)}")

    if font_dir := os.getenv("YUMARK_FONTS"):
        # Leave a partial family in the directory to catch mixed metrics.
        partial = root / "partial"
        partial.mkdir()
        for name in ("latinmodern-math", "HaranoAjiMincho-Regular",
                     "HaranoAjiGothic-Medium", "lmroman10-regular"):
            shutil.copyfile(Path(font_dir) / (name + ".otf"), partial / (name + ".otf"))
        run(root, "yulang", "article.yu", "-o", "fallback.pdf",
            env={**os.environ, "YUMARK_FONTS": str(partial)})
        _, fallback = positions(root, "fallback.pdf")
        if not any(f.startswith("HaranoAjiMincho") for f in fallback) or any(
                f.startswith("LMRoman") for f in fallback):
            raise ValueError(f"Expected the previous body fonts, got {fallback}")
        print("Partial family falls back to Harano Aji.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
