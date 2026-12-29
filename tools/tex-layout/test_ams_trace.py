#!/usr/bin/env python3
"""Parser and comparison regressions. These tests need neither TeX nor fonts."""
from pathlib import Path
import tempfile
import unittest

from ams_trace import PT, compare, native_log, overprint, tex_log


class Trace(unittest.TestCase):
    def test_overprint_joins_the_accent_only_over_its_base(self):
        marks = [[100, 10, "´", 15.5]]
        self.assertEqual(overprint(marks, 15.5, 100, 20, "e"), "e")
        self.assertEqual(overprint(marks, 10.3, 102, 15.2, "e"), "e")
        self.assertEqual(overprint(marks, 10.3, 100, 15.2, "e"), "e\u0301")
        self.assertEqual(marks, [])

    def test_shipout_only_and_later_tie(self):
        data = r"""AMSREF baselineskip=12.0pt
%% goal height=100.0, max depth=4.0
% t=90.0 plus 12.0 g=100.0 b=0 p=0 c=0#
% t=100.0 plus 12.0 g=100.0 b=0 p=0 c=0#
% t=110.0 plus 12.0 g=100.0 b=* p=0 c=*
Underfull \vbox
...\glue(\topskip) 0.0
...\hbox(7.0+2.0)x999.0
Completed box being shipped out [1]
...\glue(\topskip) 3.0
...\hbox(7.0+2.0)x100.0, glue set - 0.5
....\glue 3.0 plus 2.0 minus 1.0
....\kern-0.25
....\hbox(1.0+0.0)x3.0
.....\glue 3.0 plus 2.0 minus 1.0
...\penalty 10000
...\hbox(7.0+2.0)x100.0, glue set 5.0fil
....\glue(\parfillskip) 0.0 plus 1.0fil
"""
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "reference.log"
            path.write_text(data, encoding="utf-8")
            result = tex_log(path)
        self.assertEqual(result["settings"]["baselineskip"], "12.0pt")
        page, = result["pages"]
        self.assertEqual([i for i, c in enumerate(page["candidates"]) if c.get("chosen")], [1])
        self.assertIsNone(page["candidates"][-1]["badness"])
        a, b = page["boxes"]
        self.assertAlmostEqual(a["natural"], 100.5 * PT, places=5)
        self.assertAlmostEqual(a["kerns"][0], -0.25 * PT, places=5)
        self.assertAlmostEqual(b["natural"], 95 * PT, places=5)
        self.assertIn(r"\penalty 10000", b["before"])

    def test_native_only_final_layout(self):
        data = b"""other diagnostic
YUMARK_AMS {"kind":"frame","height":55}
YUMARK_AMS {"kind":"row","paragraph":1,"start":0,"end":1}
YUMARK_AMS {"kind":"paragraph","id":0}
YUMARK_AMS {"kind":"break","start":2,"end":4,"natural":35}
YUMARK_AMS {"kind":"frame","height":50}
YUMARK_AMS {"kind":"row","paragraph":0,"start":2,"end":4}
"""
        row, = native_log(data)["rows"]
        self.assertEqual(row["break"]["natural"], 35)
        with self.assertRaisesRegex(ValueError, "layout-trace"):
            native_log(b"")

    def test_float_probe_does_not_replace_an_accepted_plan(self):
        head = b'YUMARK_AMS {"kind":"frame","height":50}\n'
        row = b'YUMARK_AMS {"kind":"row","paragraph":0,"start":2,"end":4}\n'
        plan = b'YUMARK_AMS {"kind":"page-plan"}\n'
        full = b"""YUMARK_AMS {"kind":"page-search","method":"tex"}
YUMARK_AMS {"kind":"candidate","first":0,"end":2}
YUMARK_AMS {"kind":"candidate","first":2,"end":4}
"""
        other = b'YUMARK_AMS {"kind":"page-search","method":"yumark"}\n'
        first = head + other + plan + full + plan + other + row
        result = native_log(first)
        self.assertEqual(result["method"], "tex")
        self.assertEqual([page[0]["end"] for page in result["candidates"]], [2, 4])
        result = native_log(first + head + other + row)
        self.assertEqual(result["method"], "yumark")
        self.assertEqual(result["candidates"], [])

    def test_unmatched_rows_are_counted_on_both_sides(self):
        def sheet(y):
            return dict(width=500, height=700, lines=[dict(key="abc", positions=[1, 2, 3], y=y)])

        result = compare([sheet(5), sheet(10), sheet(15)], [sheet(3)], 1)
        self.assertEqual(result["first"]["dy"], -2)
        self.assertEqual(result["first_break"], dict(page=2, reason="missing page"))
        self.assertEqual((result["matching"], result["lines"]), (1, 3))
        self.assertEqual((result["within"], result["compared"]), (0, 3))
        self.assertIsNotNone(compare([], [sheet(1)], 1)["first"])


if __name__ == "__main__":
    unittest.main()
