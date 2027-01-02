#!/usr/bin/env python3
"""Compare grayscale raster coverage and axis-aligned rules on each PDF page.

    python3 -B compare_ink.py original.pdf before.pdf after.pdf --out results --dpi 144

No registration, rescaling to fit, or text extraction. The page index and
top-left corner are the anchors. Coordinates are in PDF points (1/72 inch).
"""
import argparse
from collections import Counter, defaultdict, deque
from contextlib import ExitStack
import csv
from dataclasses import dataclass
import json
from pathlib import Path

import numpy as np
import pymupdf as pdf


BAND_BP = 24
TOLERANCE_BP = 3
DIMENSIONS = ("x", "y", "length", "width")
BAND_FIELDS = ("version", "page_no", "rank", "y0_bp", "y1_bp", "absolute_diff")
RULE_FIELDS = (
    "version", "page_no", "vertical", "reference_id", "output_id",
    *(f"{prefix}_{dim}_bp" for prefix in ("reference", "output", "delta") for dim in DIMENSIONS),
)


@dataclass(frozen=True)
class Rule:
    vertical: bool
    x: float
    y: float
    length: float
    width: float

    def distance(self, other):
        """Largest displacement of either endpoint on either coordinate."""
        half = abs(self.length - other.length) / 2
        return max(abs(self.x - other.x) + (0 if self.vertical else half),
                   abs(self.y - other.y) + (half if self.vertical else 0))


def extract_rules(drawings, rotation):
    """Normalize strokes and narrow filled bars to page-space centerlines."""
    for path in drawings:
        stroke = path["stroke_opacity"] if "s" in path["type"] else 0
        fill = path["fill_opacity"] if "f" in path["type"] else 0
        width = path["width"] if stroke else 0
        for item in path["items"]:
            if item[0] == "re":
                rect = item[1] * rotation
                w, h = rect.width, rect.height
                x, y = (rect.x0 + rect.x1) / 2, (rect.y0 + rect.y1) / 2
                if fill and 0 < min(w, h) <= 2 and max(w, h) >= 3 * min(w, h):
                    yield Rule(h > w, x, y, max(w, h) + width, min(w, h) + width)
                elif stroke and w and h:
                    for edge in (rect.y0, rect.y1):
                        yield Rule(False, x, edge, w, width)
                    for edge in (rect.x0, rect.x1):
                        yield Rule(True, edge, y, h, width)
            elif item[0] == "l" and stroke:
                a, b = item[1] * rotation, item[2] * rotation
                dx, dy = abs(b.x - a.x), abs(b.y - a.y)
                if min(dx, dy) < 1e-4 < max(dx, dy):
                    yield Rule(dy > dx, (a.x + b.x) / 2, (a.y + b.y) / 2, max(dx, dy), width)


def pair_rules(reference, output):
    """Maximize one-to-one matches, preferring nearby lines and similar widths."""
    # A candidate's center cannot move more than either endpoint. Restrict
    # the search to neighboring squares even on pages with many table rules.
    def cell(line):
        return int(line.x // TOLERANCE_BP), int(line.y // TOLERANCE_BP)

    grid = defaultdict(list)
    for j, line in enumerate(output):
        x, y = cell(line)
        grid[line.vertical, x, y].append(j)
    choices = {}
    for i, line in enumerate(reference):
        x, y = cell(line)
        options = []
        for u in range(x - 1, x + 2):
            for v in range(y - 1, y + 2):
                for j in grid.get((line.vertical, u, v), ()):
                    distance = line.distance(output[j])
                    if distance <= TOLERANCE_BP:
                        options.append((distance, abs(line.width - output[j].width), j))
        if options:
            choices[i] = sorted(options)

    # If the nearest candidate is taken, search for a free alternative
    # before displacing a previous match along the alternating path.
    matches, owners = {}, {}
    for start in sorted(choices, key=lambda k: choices[k][0]):
        queue, previous = deque([start]), {}
        while queue:
            i = queue.popleft()
            for _, _, j in choices[i]:
                if j in previous:
                    continue
                previous[j] = i
                if j in owners:
                    queue.append(owners[j])
                else:
                    while j is not None:
                        i = previous[j]
                        owners[j] = i
                        old = matches.get(i)
                        matches[i] = j
                        j = old
                    queue.clear()
                    break
    for i in range(len(reference)):
        yield i, matches.get(i)
    for j in range(len(output)):
        if j not in owners:
            yield None, j


def rule_rows(version, page_no, reference, output):
    for i, j in pair_rules(reference, output):
        a = reference[i] if i is not None else None
        b = output[j] if j is not None else None
        row = dict(version=version, page_no=page_no, vertical=int((a or b).vertical),
                   reference_id=i + 1 if a else None, output_id=j + 1 if b else None)
        for dim in DIMENSIONS:
            if a:
                row[f"reference_{dim}_bp"] = getattr(a, dim)
            if b:
                row[f"output_{dim}_bp"] = getattr(b, dim)
            if a and b:
                row[f"delta_{dim}_bp"] = getattr(b, dim) - getattr(a, dim)
        yield row


@dataclass
class Page:
    size: tuple
    ink: np.ndarray
    drawings: int
    rules: list


def read_page(doc, index, dpi):
    if index >= len(doc):
        return Page((None, None), np.empty((0, 0), dtype=np.uint8), 0, [])
    page = doc[index]
    pix = page.get_pixmap(dpi=dpi, colorspace=pdf.csGRAY, alpha=False, annots=False)
    ink = 255 - np.frombuffer(pix.samples_mv, np.uint8).reshape(pix.height, pix.width)
    # get_drawings has no annots=False. Copy only the current page into
    # memory without its annotation appearances, leaving the input intact.
    if page.annot_xrefs():
        with pdf.open() as clean:
            clean.insert_pdf(doc, from_page=index, to_page=index, links=False, annots=False, widgets=False)
            drawings = clean[0].get_drawings()
    else:
        drawings = page.get_drawings()
    return Page((page.rect.width, page.rect.height), ink, len(drawings),
                list(extract_rules(drawings, page.rotation_matrix)))


def coverage(reference, output):
    """Treat uncovered margins and missing pages as white, preserving all ink."""
    h, w = reference.shape
    rows, cols = output.shape
    delta = np.zeros((max(rows, h), max(cols, w)), dtype=np.int16)
    delta[:rows, :cols] = output
    delta[:h, :w] -= reference
    np.abs(delta, out=delta)
    return delta.sum(axis=1, dtype=np.int64)


def ink_stats(ref, out, diff):
    # Keep integer sums through document aggregation, including very
    # faint pixels. A shift contributes both lighter and darker areas.
    return dict(reference_ink=ref / 255, output_ink=out / 255, absolute_diff=diff / 255,
                darker=(diff + out - ref) / 510, lighter=(diff + ref - out) / 510,
                diff_ratio=diff / ref if ref else None)


def band_rows(version, page_no, sums, dpi):
    step = max(1, round(BAND_BP * dpi / 72))
    masses = np.add.reduceat(sums, np.arange(0, len(sums), step))
    starts = sorted(np.flatnonzero(masses), key=lambda i: -masses[i])
    for rank, i in enumerate(starts, 1):
        start = int(i) * step
        yield dict(version=version, page_no=page_no, rank=rank,
                   y0_bp=start * 72 / dpi, y1_bp=min(start + step, len(sums)) * 72 / dpi,
                   absolute_diff=int(masses[i]) / 255)


def analyze(reference, versions, dpi=144):
    """Share one raster of the current reference page across all outputs."""
    if dpi <= 0:
        raise ValueError("dpi must be positive")
    pages, bands, rules = [], [], []
    totals = {name: Counter() for name in versions}
    peaks = {name: {} for name in versions}
    with ExitStack() as stack:
        def opened(path):
            doc = stack.enter_context(pdf.open(path))
            if not doc.is_pdf or doc.is_repaired or doc.needs_pass or not len(doc):
                raise ValueError("Expected a readable, unencrypted PDF with at least one page")
            return doc

        original = opened(reference)
        outputs = {name: opened(path) for name, path in versions.items()}
        for index in range(max(map(len, [original, *outputs.values()]))):
            a = read_page(original, index, dpi)
            ref = int(a.ink.sum())
            for name, doc in outputs.items():
                if index >= max(len(original), len(doc)):
                    continue
                b = read_page(doc, index, dpi)
                out = int(b.ink.sum())
                sums = coverage(a.ink, b.ink)
                diff = int(sums.sum())
                bands.extend(band_rows(name, index + 1, sums, dpi))
                pairs = list(rule_rows(name, index + 1, a.rules, b.rules))
                rules.extend(pairs)
                matched = [r for r in pairs if r["reference_id"] and r["output_id"]]
                counts = dict(
                    identical_pages=int(not diff and a.ink.shape == b.ink.shape),
                    size_changes=int(index < min(len(original), len(doc)) and a.size != b.size),
                    missing_pages=int(index >= len(doc)), extra_pages=int(index >= len(original)),
                    reference_drawings=a.drawings, output_drawings=b.drawings,
                    reference_rules=len(a.rules), output_rules=len(b.rules), matched_rules=len(matched),
                    missing_rules=len(a.rules) - len(matched), extra_rules=len(b.rules) - len(matched),
                )
                maxima = {
                    f"max_{key}_bp": max((abs(r[f"delta_{axis}_bp"]) for r in matched for axis in axes),
                                         default=None)
                    for key, axes in (("position", ("x", "y")), ("length", ("length",)), ("width", ("width",)))
                }
                pages.append(dict(version=name, page_no=index + 1,
                                  reference_width_bp=a.size[0], reference_height_bp=a.size[1],
                                  output_width_bp=b.size[0], output_height_bp=b.size[1],
                                  **counts, **ink_stats(ref, out, diff), **maxima))
                total = totals[name]
                total.update(counts, ref=ref, out=out, diff=diff)
                for key, value in maxima.items():
                    previous = peaks[name].get(key)
                    if previous is None or (value is not None and previous < value):
                        peaks[name][key] = value
        summary = []
        for name, doc in outputs.items():
            total = totals[name]
            ink = ink_stats(total.pop("ref"), total.pop("out"), total.pop("diff"))
            summary.append(dict(version=name, dpi=dpi, pages=len(original), output_pages=len(doc),
                                **total, **ink, **peaks[name]))
    return summary, pages, bands, rules


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reference", type=Path)
    parser.add_argument("outputs", type=Path, nargs="+")
    parser.add_argument("--out", type=Path, help="write the four ink CSV files to this directory")
    parser.add_argument("--dpi", type=int, default=144)
    args = parser.parse_args(argv)
    versions = {f"output{i}": path for i, path in enumerate(args.outputs, 1)}
    try:
        summary, pages, bands, rules = analyze(args.reference, versions, args.dpi)
        if args.out:
            args.out.mkdir(parents=True, exist_ok=True)
            for stem, rows, fields in [
                ("summary", summary, summary[0].keys()), ("pages", pages, pages[0].keys()),
                ("bands", bands, BAND_FIELDS), ("rules", rules, RULE_FIELDS),
            ]:
                with (args.out / f"ink-{stem}.csv").open("w", encoding="utf-8-sig", newline="") as out:
                    writer = csv.DictWriter(out, fieldnames=fields)
                    writer.writeheader()
                    writer.writerows(rows)
        print(json.dumps(summary, indent=2))
    except (OSError, ValueError, RuntimeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
