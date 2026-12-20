#!/usr/bin/env python3
"""Compare natural page breaks and baselines in 10 pt amsart and native Yumark.

Requires pdflatex, mutool, and a yulang installation with Latin Modern fonts.
Set YULANG to test a particular executable and YUMARK_FONTS for its fonts.
"""
from collections import Counter
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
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

"""

FRONT = ("Notes on intervals", "Temi Narita",
         "Abstract. We describe a map between two intervals.", "1. Introduction")
TOLERANCE = 1.0  # PDF bp from the top edge, as in check-yumark-ams-article.py


def run(root, *args):
    proc = subprocess.run(args, cwd=root, capture_output=True, timeout=60)
    if proc.returncode:
        raise RuntimeError(f"{args} failed\n{(proc.stdout + proc.stderr).decode(errors='replace')}")
    return proc.stdout


def normalized(text):
    return "".join(text.casefold().split())


def measure(root, filename, labels):
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", filename)
    pages = ET.fromstring(xml).findall("page")
    markers = {normalized(text): text for text in (*FRONT, *labels)}
    found = {}
    for number, page in enumerate(pages, 1):
        if (float(page.get("width")), float(page.get("height"))) != (612, 792):
            raise ValueError(f"{filename} page {number} is not US Letter")
        # Join text runs on the same baseline, including the small-caps heading.
        rows = []
        for ch in sorted(page.iter("char"), key=lambda c: float(c.get("y"))):
            y = float(ch.get("y"))
            if not rows or y - rows[-1][0] > 0.1:
                rows.append((y, []))
            rows[-1][1].append(ch)
        for y, chars in rows:
            chars.sort(key=lambda ch: float(ch.get("x")))
            key = normalized("".join(ch.get("c") for ch in chars))
            label = markers.get(key)
            if label is None or (number > 1 and label in FRONT):
                continue  # Ignore folios and repeated running heads.
            if label in found:
                raise ValueError(f"{filename} duplicates {label!r}")
            found[label] = (number, y)
    for label in markers.values():
        if label not in found:
            raise ValueError(f"{filename} lacks a single line for {label!r}")
    if list(found) != list(markers.values()):
        raise ValueError(f"{filename} changed reading order")
    return len(pages), found


def check(root, yulang, count):
    # Keep every paragraph on one line to isolate vertical page composition.
    labels = [f"Row {i:03d} is a short paragraph about intervals." for i in range(1, count + 1)]
    body = "\n\n".join(labels) + "\n"
    (root / "ref.tex").write_text(TEX + body + "\\end{document}\n", encoding="utf-8")
    (root / "article.yu").write_text(YUMARK + body, encoding="utf-8")
    run(root, "pdflatex", "-no-shell-escape", "-interaction=batchmode",
        "-halt-on-error", "ref.tex")
    run(root, yulang, "article.yu", "-o", "article.pdf")
    pages, expected = measure(root, "ref.pdf", labels)
    actual_pages, actual = measure(root, "article.pdf", labels)
    if pages < 3:
        raise ValueError("Reference must exercise at least three pages")
    for name, positions in (("amsart", expected), ("Yumark", actual)):
        rows = Counter(positions[label][0] for label in labels)
        print(f"{name:6} paragraphs per page {list(rows.values())}")
    errors = []
    if pages != actual_pages:
        errors.append(f"Expected {pages} pages, got {actual_pages}")
    for label, (page, y) in expected.items():
        other_page, other_y = actual[label]
        if page != other_page or abs(y - other_y) > TOLERANCE:
            errors.append(f"{label!r} expected p.{page} at {y:.3f} bp, "
                          f"got p.{other_page} at {other_y:.3f} bp")
    if errors:
        raise SystemExit(f"{len(errors)} differences\n" + "\n".join(errors[:5]))
    dy = max(abs(y - actual[label][1]) for label, (_, y) in expected.items())
    print(f"All {count} paragraphs and front matter match over {pages} pages, "
          f"maximum baseline difference {dy:.3f} bp")


if __name__ == "__main__":
    executable = os.getenv("YULANG", "yulang")
    path = shutil.which(executable)
    if path is None:
        raise SystemExit(f"Cannot find {executable}")
    # Changing the length of the tail should not rebalance earlier pages.
    for count in (163, 103):
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp), Path(path).resolve(), count)
