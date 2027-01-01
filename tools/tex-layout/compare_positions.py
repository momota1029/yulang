#!/usr/bin/env python3
"""Diagnose text layout differences between PDFs using PyMuPDF.

    python3 compare_positions.py original.pdf before.pdf after.pdf --out results

Each output (output1, output2, ...) is compared on the same set of anchors.
An anchor is the central glyph of a 13-character alphanumeric window occurring
once in every PDF after NFKC normalization. Windows may span page boundaries.
The summary includes coverage counts. Missing text, repeated windows, drawings
and the shapes of glyphs are outside the position comparison.

Reports include counts without paths or manuscript text. The optional CSVs
summary.csv and per-page.csv group results by output and by reference page.
The categories describe observed geometry. A line break can cause vertical
shifts on many subsequent lines. Measurements use PDF points (1/72 inch).
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import unicodedata


CATEGORIES = ("match", "page", "reflow", "size", "vertical", "horizontal", "spacing", "isolated")


def anchors(chars):
    """Index unique windows by the center's (page, x, baseline, font size)."""
    text = "".join(record[0] for record in chars)
    hits = {}
    for i in range(6, len(text) - 6):
        key = text[i - 6:i + 7]
        hits[key] = None if key in hits else chars[i][1:]
    return {key: point for key, point in hits.items() if point is not None}


def unique(path):
    """Extract normalized letters and numbers in PDF text order."""
    try:
        import pymupdf as pdf
    except ModuleNotFoundError:
        import fitz as pdf

    with pdf.open(path) as doc:
        if doc.is_repaired or doc.needs_pass or not len(doc):
            raise ValueError("Expected a readable, unencrypted PDF with at least one page")
        chars = [
            (c, page.number + 1, *glyph["origin"], span["size"])
            for page in doc
            for block in page.get_text("rawdict", flags=0)["blocks"]
            for line in block.get("lines", ())
            for span in line["spans"]
            for glyph in span["chars"]
            for c in unicodedata.normalize("NFKC", glyph["c"])
            if c.isalnum()
        ]
        return len(doc), anchors(chars)


def rows(pairs, side):
    """Group one page's anchors within 0.4 pt of each row's first baseline."""
    groups = []
    for i in sorted(range(len(pairs)), key=lambda i: pairs[i][side][2]):
        y = pairs[i][side][2]
        if not groups or y - start > 0.4:
            start = y
            groups.append([])
        groups[-1].append(i)
    return groups


def classify(pairs):
    """Assign one category per anchor on a single reference page."""
    same = [(a, b) for a, b in pairs if a[0] == b[0]]
    counts = Counter(page=len(pairs) - len(same))
    reference = rows(same, 0)
    wraps = set()
    # Check both splits and joins. Require at least two anchors on each
    # side of a vertical spread over 4 pt to avoid one stray annotation.
    for other, groups in ((1, reference), (0, rows(same, 1))):
        for group in groups:
            if len(group) >= 4:
                ys = sorted(same[i][other][2] for i in group)
                if ys[-2] - ys[1] > 4:
                    wraps.update(group)

    for group in reference:
        # Trim the outer tenth at each end to distinguish translation
        # of a whole line from variation in the spacing along it.
        shifts = sorted(same[i][1][1] - same[i][0][1] for i in group)
        trim = len(shifts) // 10
        rigid = shifts[-trim - 1] - shifts[trim] <= 0.5
        for i in group:
            a, b = same[i]
            dx, dy, size = (abs(x - y) for x, y in zip(a[1:], b[1:]))
            if dx <= 1 and dy <= 1 and size <= 0.1:
                category = "match"
            elif i in wraps:
                category = "reflow"
            elif size > 0.1:
                category = "size"
            elif dy > 1:
                category = "vertical"
            elif len(group) < 4:
                category = "isolated"
            elif rigid:
                category = "horizontal"
            else:
                category = "spacing"
            counts[category] += 1
    return {key: counts[key] for key in CATEGORIES}


def analyze(code, ref_path, versions):
    """Return summary rows and reference-page rows for a name-to-PDF mapping."""
    n, ref = unique(ref_path)
    variants = {name: unique(path) for name, path in versions.items()}
    keys = set(ref)
    for _, points in variants.values():
        keys.intersection_update(points)
    pages = defaultdict(list)
    for key in keys:
        pages[ref[key][0]].append(key)

    summary, counts = [], []
    for name, (nb, points) in variants.items():
        total = Counter()
        for p in range(1, n + 1):
            pairs = [(ref[k], points[k]) for k in pages[p]]
            cats = classify(pairs)
            total.update(cats)
            counts.append(dict(id=code, version=name, page_no=p, common=len(pairs), **cats))
        summary.append(dict(
            id=code, version=name, pages=n, output_pages=nb, reference_unique=len(ref),
            output_unique=len(points), common=len(keys), **total,
        ))
    return summary, counts


def save(dest, items):
    with Path(dest).open("w", encoding="utf-8-sig", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=items[0].keys())
        writer.writeheader()
        writer.writerows(items)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reference", type=Path)
    parser.add_argument("outputs", type=Path, nargs="+")
    parser.add_argument("--out", type=Path, help="write summary and per-page CSV files to this directory")
    args = parser.parse_args(argv)
    versions = {f"output{i}": path for i, path in enumerate(args.outputs, 1)}
    try:
        summary, pages = analyze("sample", args.reference, versions)
    except ModuleNotFoundError:
        parser.error("PDF extraction requires PyMuPDF")
    except (OSError, ValueError, RuntimeError) as error:
        parser.error(str(error))
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        save(args.out / "summary.csv", summary)
        save(args.out / "per-page.csv", pages)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
