#!/usr/bin/env python3
"""PDF position regressions using synthetic coordinates. No fonts required."""
from contextlib import redirect_stdout
import csv
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import compare_positions as positions


def line(shifts, y=10):
    return [((1, i, y, 10), (1, i + dx, y, 10)) for i, dx in enumerate(shifts)]


class Positions(unittest.TestCase):
    def test_windows_exclude_every_occurrence_of_repeated_text(self):
        def extract(text):
            return positions.anchors([(c, 1, i, 10, 12) for i, c in enumerate(text)])

        key = "abcdefghijklm"
        self.assertEqual(extract(key[:-1]), {})
        self.assertEqual(extract(key), {key: (1, 6, 10, 12)})
        self.assertNotIn(key, extract(key * 3))

    def test_match_tolerances_and_priority(self):
        origin = (1, 10, 10, 10)
        points = [
            (1, 11, 9, 10.1), (2, 10, 10, 15),
            (1, 12, 12, 11), (1, 10, 12, 10),
        ]
        cats = positions.classify([(origin, point) for point in points])
        self.assertEqual({k for k in cats if cats[k]}, {"match", "page", "size", "vertical"})
        self.assertEqual(sum(cats.values()), len(points))

    def test_line_splits_and_joins_retain_matching_points(self):
        pairs = line([0, 0]) + [((1, x, 10, 10), (1, x, 22, 11)) for x in (2, 3)]
        for case in (pairs, [(b, a) for a, b in pairs]):
            cats = positions.classify(case)
            self.assertEqual((cats["match"], cats["reflow"]), (2, 2))
        # A single outlier along the same baseline does not trigger reflow.
        self.assertEqual(positions.classify(line([0] * 3) + pairs[-1:])["size"], 1)

    def test_horizontal_motion_uses_each_reference_baseline(self):
        pairs = line([2] * 8 + [9, -9]) + line([2, 3, 4, 5], 24) + line([8, 8], 44)
        cats = positions.classify(pairs)
        self.assertEqual((cats["horizontal"], cats["spacing"], cats["isolated"]), (10, 4, 2))

    def test_cli_uses_shared_anchors_and_reports_no_pdf_text_or_paths(self):
        a = (1, 3, 10, 10)
        b = (2, 3, 10, 10)
        inputs = [(2, {"secret": a, "other": b}), (1, {"secret": a}), (2, {"secret": b, "other": b})]
        with tempfile.TemporaryDirectory() as root, patch.object(positions, "unique", side_effect=inputs):
            out = Path(root) / "results"
            stdout = StringIO()
            with redirect_stdout(stdout):
                positions.main(["input", "private.pdf", "second", "--out", str(out)])
            summary = json.loads(stdout.getvalue())
            self.assertEqual([row["common"] for row in summary], [1, 1])
            self.assertEqual((summary[0]["match"], summary[1]["page"]), (1, 1))
            with (out / "per-page.csv").open(encoding="utf-8-sig") as file:
                self.assertEqual([r["common"] for r in csv.DictReader(file)], ["1", "0", "1", "0"])
            for report in (stdout.getvalue(), *(p.read_text(encoding="utf-8-sig") for p in out.iterdir())):
                self.assertNotIn("secret", report)
                self.assertNotIn("private.pdf", report)


if __name__ == "__main__":
    unittest.main()
