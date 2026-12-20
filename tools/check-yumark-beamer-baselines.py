#!/usr/bin/env python3
"""Compare native Yumark slides with the default 16:9 Beamer theme.

Requires pdflatex, mutool and yulang on PATH. Set YULANG to select a
different binary and YUMARK_FONTS to point at the bundled font directory.
Coordinates are in PDF bp from the top left of the page.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import xml.etree.ElementTree as ET


# The last line may or may not have a descender. Vary the number of
# paragraphs to detect a fixed top position as well as incorrect leading.
PARAGRAPHS = ("Alpha", "Beta", "Gamma")
CASES = [(title, PARAGRAPHS[:n]) for title in ("Title", "") for n in (1, 2, 3)]
# Short and normal display skips, each followed immediately by a pause.
PRECEDING = ("Beta $x=1$", "Beta $x=1$ measured from the beginning of the preceding text.")
PAGE_TOLERANCE = 0.01
BASELINE_TOLERANCE = 1.0


def write_sources(root, size):
    tex = [rf"\documentclass[aspectratio=169,{size}pt]{{beamer}}", r"\begin{document}"]
    writer = "write_presentation" if size == 11 else "write_configured 10 28 28 4"
    yu = ["use std::mark::format::*", "use std::mark::typeset::*",
          "use std::mark::beamer::*", writer + " manuscript::get()", "", "...", ""]
    for title, paragraphs in CASES:
        body = "\n\n".join(paragraphs)
        heading = "{" + title + "}" if title else ""
        tex.extend([r"\begin{frame}" + heading, body, r"\end{frame}"])
        yu.extend([rf"\slide[{title}]{{", "", body, "", "}", ""])
    for previous in PRECEDING:
        tex.extend([r"\begin{frame}{Title}", "", "Alpha", "", previous,
                    r"\[ y=x+1 \]", "", r"\pause", "", "Delta", "",
                    "Echo", "", "Final", "", r"\end{frame}"])
        yu.extend([r"\slide[Title]{", "", "Alpha", "", previous,
                   "$$ y=x+1 $$", "", r"\pause()", "", "Delta", "",
                   "Echo", "", "Final", "", "}", ""])
    tex.append(r"\end{document}")
    (root / "ref.tex").write_text("\n".join(tex) + "\n", encoding="utf-8")
    (root / "native.yu").write_text("\n".join(yu), encoding="utf-8")


def run(root, *args):
    proc = subprocess.run(args, cwd=root, capture_output=True, timeout=60)
    if proc.returncode:
        log = (proc.stdout + proc.stderr).decode(errors="replace")
        raise RuntimeError(f"{args} failed\n{log}")
    return proc.stdout


def pages(root, name):
    xml = run(root, "mutool", "draw", "-q", "-F", "stext", "-o", "-", name)
    result = ET.fromstring(xml).findall("page")
    expected = len(CASES) + 2 * len(PRECEDING)
    if len(result) != expected:
        raise ValueError(f"{name} has {len(result)} pages, expected {expected}")
    return result


def baselines(page, expected, label):
    rows = []
    for line in page.iter("line"):
        chars = list(line.iter("char"))
        if chars:
            word = "".join(c.get("c") for c in chars)
            rows.append((word, float(chars[0].get("x")), float(chars[0].get("y"))))
    words = tuple(row[0] for row in rows)
    if words != expected:
        raise ValueError(f"{label} has lines {words}, expected {expected}")
    return rows


def overlay_positions(pair):
    def positions(page):
        found = {}
        for char in page.iter("char"):
            c = char.get("c")
            if c == "𝑦":
                c = "y"
            if c in "TAByDEF":
                if c in found:
                    raise ValueError(f"Duplicate marker {c}")
                found[c] = (float(char.get("x")), float(char.get("y")))
        return found

    first, last = map(positions, pair)
    if set(first) != set("TABy") or set(last) != set("TAByDEF"):
        raise ValueError(f"Unexpected overlay contents {list(first)} -> {list(last)}")
    if any(last[key] != pos for key, pos in first.items()):
        raise ValueError("A visible marker moved when the next step appeared")
    return last


def check(root, size, yulang):
    write_sources(root, size)
    run(root, "pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
        "-halt-on-error", "ref.tex")
    run(root, yulang, "native.yu", "-o", "native.pdf")
    reference = pages(root, "ref.pdf")
    native = pages(root, "native.pdf")
    failures = []
    for (title, body), ref, actual in zip(CASES, reference, native):
        case = f"{size}pt {title or 'none':5} {len(body)}"
        for axis in ("width", "height"):
            delta = float(actual.get(axis)) - float(ref.get(axis))
            if abs(delta) > PAGE_TOLERANCE:
                failures.append(f"{case} {axis} delta {delta:+.4f} bp")
        expected = (title,) + body if title else body
        left = baselines(ref, expected, f"{case} Beamer")
        right = baselines(actual, expected, f"{case} Yumark")
        for (word, x, y), (_, u, v) in zip(left, right):
            dx, dy = u - x, v - y
            label = f"{case} {word:5}"
            print(f"{label} {x:8.3f} {y:8.3f} {u:8.3f} {v:8.3f} {dx:8.3f} {dy:8.3f}")
            if max(abs(dx), abs(dy)) > BASELINE_TOLERANCE:
                failures.append(f"{label} delta ({dx:+.3f}, {dy:+.3f}) bp")
    for i, previous in enumerate(PRECEDING):
        start = len(CASES) + 2 * i
        ref = overlay_positions(reference[start:start+2])
        actual = overlay_positions(native[start:start+2])
        for c, (x, y) in ref.items():
            u, v = actual[c]
            if max(abs(u - x), abs(v - y)) > BASELINE_TOLERANCE:
                failures.append(f"{size}pt {previous} {c} delta ({u-x:+.3f}, {v-y:+.3f}) bp")
        print(f"{size}pt {previous}  overlay positions stable, "
              f"max baseline delta {max(abs(actual[c][1]-ref[c][1]) for c in ref):.3f} bp")
    return failures


if __name__ == "__main__":
    binary = os.environ.get("YULANG", "yulang")
    yulang = shutil.which(binary)
    if not yulang:
        raise SystemExit(f"Cannot find Yulang executable {binary!r}")
    yulang = Path(yulang).absolute()
    print("Size Frame N Word   Beamer x Beamer y     Yu x     Yu y       dx       dy  (bp)")
    failures = []
    for size in (11, 10):
        with tempfile.TemporaryDirectory() as tmp:
            failures.extend(check(Path(tmp), size, yulang))
    if failures:
        raise SystemExit("Beamer layout differences:\n" + "\n".join(failures))
