#!/usr/bin/env python3
"""Synthetic PDF regressions for compare_ink. No TeX installation required."""
from contextlib import redirect_stdout
import csv
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest

import numpy as np
import pymupdf as pdf

import compare_ink as ink


def bar(page, box):
    page.draw_rect(box, color=None, fill=(0,))


class Ink(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def document(self, name, *pages):
        path = self.root / name
        with pdf.open() as doc:
            for paint in pages:
                paint(doc.new_page(width=72, height=72))
            doc.save(path)
        return path

    def test_white_extension_and_signed_coverage(self):
        ref = np.array([[255, 0, 128], [32, 0, 0]], dtype=np.uint8)
        out = np.array([[0], [64], [255]], dtype=np.uint8)
        sums = ink.coverage(ref, out)
        self.assertEqual(list(sums), [383, 32, 255])
        stats = ink.ink_stats(415, 319, int(sums.sum()))
        self.assertEqual(stats["absolute_diff"], 670 / 255)
        self.assertEqual(stats["darker"], 287 / 255)
        self.assertEqual(stats["lighter"], 383 / 255)
        self.assertEqual(stats["diff_ratio"], 670 / 415)

    def test_origin_is_fixed_and_missing_pages_are_not_blank_matches(self):
        def blank(page):
            pass

        def small(page):
            page.set_cropbox(pdf.Rect(0, 0, 36, 72))

        source = self.document("source.pdf", lambda p: bar(p, (0, 2, 8, 4)), blank, blank)
        short = self.document("a.pdf", lambda p: bar(p, (1, 2, 9, 4)), small)
        long = self.document("b.pdf", lambda p: bar(p, (0, 2, 8, 4)), blank, blank,
                             lambda p: bar(p, (4, 24, 8, 25)))
        summary, pages, bands, _ = ink.analyze(source, {"a": short, "b": long}, 72)
        a, b = summary
        self.assertEqual((a["pages"], a["output_pages"], a["missing_pages"]), (3, 2, 1))
        self.assertEqual((a["size_changes"], a["identical_pages"]), (1, 0))
        self.assertEqual((a["darker"], a["lighter"], a["diff_ratio"]), (2, 2, .25))
        self.assertEqual((b["identical_pages"], b["extra_pages"], b["extra_rules"]), (3, 1, 1))
        self.assertEqual(b["absolute_diff"], 4)
        self.assertEqual(len(pages), 7)
        self.assertEqual([(p["page_no"], p["output_width_bp"]) for p in pages if p["size_changes"]], [(2, 36)])
        self.assertEqual([(p["page_no"], p["y0_bp"]) for p in bands], [(1, 0), (4, 24)])

    def test_rule_bars_rotation_and_no_annotation_appearances(self):
        def stroked(page):
            page.set_rotation(90)
            page.draw_line((40, 10), (10, 10), width=1)
            page.draw_line((0, 0), (20, 20))

        def filled(page):
            bar(page, (62, 11, 63.5, 43))
            bar(page, (3, 3, 20, 20))
            page.add_line_annot((4, 4), (5, 20)).update()

        a = self.document("stroke.pdf", stroked)
        b = self.document("fill.pdf", filled)
        summary, _, _, rules = ink.analyze(a, {"out": b})
        self.assertEqual((summary[0]["reference_drawings"], summary[0]["output_drawings"]), (2, 2))
        self.assertEqual(len(rules), 1)
        line = rules[0]
        self.assertEqual((line["vertical"], line["reference_x_bp"], line["reference_y_bp"]), (1, 62, 25))
        self.assertEqual((line["delta_x_bp"], line["delta_y_bp"]), (.75, 2))
        self.assertEqual((line["delta_width_bp"], line["delta_length_bp"]), (.5, 2))
        self.assertEqual(summary[0]["max_position_bp"], 2)

    def test_nearby_rules_reassign_without_duplicates_or_crossing_axes(self):
        def line(y):
            return ink.Rule(False, 20, y, 16, .5)

        # Only the first line can move to y=7. A greedy first fit at
        # y=10 would report both an extra line and a missing one.
        a = [line(10), line(12), line(40)]
        b = [line(10), line(7), ink.Rule(True, 20, 40, 16, .5)]
        self.assertEqual(list(ink.pair_rules(a, b)), [(0, 1), (1, 0), (2, None), (None, 2)])
        self.assertEqual(list(ink.pair_rules([line(1)] * 2, [line(1)])), [(0, 0), (1, None)])

    def test_cli_keeps_text_and_paths_private_and_ranks_bands(self):
        def paint(page):
            page.insert_text((4, 16), "SECRET", fontsize=7)

        def changed(page):
            paint(page)
            bar(page, (8, 24, 12, 26))
            bar(page, (8, 48, 24, 50))

        a = self.document("private.pdf", paint)
        b = self.document("review.pdf", changed)
        out = self.root / "results"
        stdout = StringIO()
        with redirect_stdout(stdout):
            ink.main([str(a), str(a), str(b), "--dpi", "144", "--out", str(out)])
        summary = json.loads(stdout.getvalue())
        self.assertEqual([r["version"] for r in summary], ["output1", "output2"])
        self.assertEqual([r["absolute_diff"] for r in summary], [0, 160])
        self.assertEqual(summary[0]["identical_pages"], 1)
        with (out / "ink-bands.csv").open(encoding="utf-8-sig") as file:
            bands = [(r["rank"], float(r["y0_bp"]), float(r["absolute_diff"])) for r in csv.DictReader(file)]
        self.assertEqual(bands, [("1", 48, 128), ("2", 24, 32)])
        self.assertEqual(len(list(out.glob("*.csv"))), 4)
        for text in [stdout.getvalue(), *(p.read_text(encoding="utf-8-sig") for p in out.iterdir())]:
            for secret in ["SECRET", str(self.root), a.name, b.name]:
                self.assertNotIn(secret, text)

    def test_blank_reference_and_empty_tables(self):
        def blank(page):
            page.add_line_annot((1, 1), (50, 1)).update()

        path = self.document("note.pdf", blank)
        plain = self.document("blank.pdf", lambda p: None)
        with redirect_stdout(StringIO()):
            ink.main([str(path), str(plain), "--out", str(self.root)])
        with (self.root / "ink-summary.csv").open(encoding="utf-8-sig") as file:
            row = next(csv.DictReader(file))
            self.assertEqual((row["identical_pages"], row["reference_ink"], row["diff_ratio"]), ("1", "0.0", ""))
        for tab in ["rules", "bands"]:
            self.assertEqual(len((self.root / f"ink-{tab}.csv").read_text().splitlines()), 1)
        with self.assertRaises(ValueError):
            ink.analyze(plain, {"out": plain}, 0)


if __name__ == "__main__":
    unittest.main()
