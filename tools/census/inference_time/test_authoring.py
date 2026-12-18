"""Check scheduling and replay recorded rounds without launching a probe."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import pairwise
from pathlib import Path
import unittest

from authoring import pair_order, summarize


class AuthoringPairs(unittest.TestCase):
    def test_balance_includes_the_last_warmup_process(self):
        for count in (4, 12):
            order = pair_order(count, balanced=True)
            self.assertEqual(len(order), count + 1)
            following = Counter((1 - previous, first) for previous, first in pairwise(order))
            self.assertEqual(following, {(i, j): count // 4 for i in (0, 1) for j in (0, 1)})
        with self.assertRaises(ValueError):
            pair_order(5, balanced=True)

    def test_two_edits_stay_in_their_pairs(self):
        order = pair_order(4, balanced=True)
        groups = [[], []]
        for i in range(4):
            groups[0].append([1_000_000] * 13)
            row = [1_000_000] * 13
            row[9] += i * 1_000_000
            row[11] += (i + 2) * 1_000_000
            groups[1].append(row)
        output = StringIO()
        with redirect_stdout(output):
            summarize(groups, order, True)
        body = output.getvalue().split("packages-edit-compile ")[1].splitlines()
        self.assertEqual(body[1:5], [
            "  0 first after other, paired delta +4.000 ms",
            "  0 first after self, paired delta +3.000 ms",
            "  1 first after other, paired delta +2.000 ms",
            "  1 first after self, paired delta +1.000 ms",
        ])

    def test_replay_alternating_logs(self):
        records = Path(__file__).resolve().parents[3] / "notes/verification/2026-12-19-writing-tools"
        for count, log in [(5, "native-shared-5.txt"), (12, "native-catalogue-12.txt")]:
            lines = (records / log).read_text().splitlines()
            order = pair_order(count)
            groups = [[], []]
            for trial, first in enumerate(order[1:], 1):
                for version in (first, 1 - first):
                    pair, side, *values = map(int, lines.pop(0).split())
                    self.assertEqual((pair, side), (trial, version))
                    groups[side].append(values)
            output = StringIO()
            with redirect_stdout(output):
                summarize(groups, order, False)
            self.assertEqual(output.getvalue().splitlines(), lines)


if __name__ == "__main__":
    unittest.main()
