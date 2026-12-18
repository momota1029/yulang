"""Check scheduling and replay recorded rounds without launching a probe."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import pairwise
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import Mock

from authoring import collect, pair_order, summarize
from authoring_slots import matches


class AuthoringPairs(unittest.TestCase):
    def test_shared_process_orders_versions_and_checks_each_output(self):
        def run(outputs):
            echo = SimpleNamespace(stdin=StringIO(), stdout=StringIO("[0]\n[1]\n[2]\n[3]\n"))
            output = Mock()
            output.read_bytes.side_effect = outputs
            versions = [(echo, output, cmd) for cmd in ("previous\n", "round\n")]
            with redirect_stdout(StringIO()):
                groups = collect(versions, [0, 1])
            self.assertEqual(echo.stdin.getvalue(), "previous\nround\nround\nprevious\n")
            self.assertEqual(groups, [[[3]], [[2]]])

        run([b"same"] * 4)
        with self.assertRaises(AssertionError):
            run([b"same"] * 3 + [b"changed"])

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

    def test_same_position_and_same_predecessor(self):
        lines = []
        for trial, first in enumerate([1, 1, 0, 0], 1):
            for pos, version in enumerate([first, 1 - first]):
                value = 10 * trial + pos
                lines.append(f"{trial} {version}" + f" {value}" * 13)
        actual = {slot: [(a[0], b[0]) for a, b in pairs]
                  for slot, pairs in matches(lines).items()}
        self.assertEqual(actual, {
            "first after self": [(30, 10)], "first after other": [(40, 20)],
            "second": [(11, 31), (21, 41)],
        })
        for bad in (lines[:-1], lines[:6], [lines[0], lines[0], *lines[2:]]):
            with self.assertRaises(ValueError):
                matches(bad)

    def test_replay_alternating_and_balanced_logs(self):
        records = Path(__file__).resolve().parents[3] / "notes/verification/2026-12-19-writing-tools"
        for count, log, balanced in [
            (5, "native-shared-5.txt", False),
            (12, "native-catalogue-12.txt", False),
            (12, "native-borrow-single-12.txt", True),
            (12, "native-start-single-12.txt", True),
        ]:
            lines = (records / log).read_text().splitlines()
            if balanced:
                slots = matches(lines)
                self.assertEqual({k: len(v) for k, v in slots.items()},
                                 {"first after self": 3, "first after other": 3, "second": 6})
            elif count == 12:
                slots = matches(lines)
                # First position: trial 2 (version 0) vs trial 1 (version 1).
                # Second position: trial 1 (version 0) vs trial 2 (version 1).
                rows = [list(map(int, line.split()))[2:] for line in lines[:4]]
                self.assertEqual(slots["first after self"][0], (rows[2], rows[0]))
                self.assertEqual(slots["second"][0], (rows[1], rows[3]))
            order = pair_order(count, balanced)
            groups = [[], []]
            for trial, first in enumerate(order[1:], 1):
                for version in (first, 1 - first):
                    pair, side, *values = map(int, lines.pop(0).split())
                    self.assertEqual((pair, side), (trial, version))
                    groups[side].append(values)
            output = StringIO()
            with redirect_stdout(output):
                summarize(groups, order, balanced)
            self.assertEqual(output.getvalue().splitlines(), lines)


if __name__ == "__main__":
    unittest.main()
