"""Named starts, attacks and motion share one clock within each cue."""

import json
import math
import unittest
from pathlib import Path
from unittest.mock import patch

import numpy as np
from movie import check_outputs
from test_score import perform
from test_timeline import manuscript
from timeline import BLOCK, FPS, mix, schedule


def block(mode, name, *effects):
    return [[mode, name], *effects, ["end_mark"]]


def orb(name):
    return ["orb", name, [1, 2, 3], 180, 260, 36, [2, [-100, 100]], [1, [0, 120, 40, 100]]]


def hits(op):
    return [(h["frame"], h["accent"]) for h in op[3]]


class LabelTests(unittest.TestCase):
    def test_linked_sound_is_protected_even_before_resolving_hits(self):
        film = manuscript(
            ["scene"], *block("hits", "bell", ["hit_sound", "film.movie/mix.wav", 70]),
            ["marks", 2, 2, [["bell", 0, 2, [[0, True]]]]], perform(2, 2, 0),
        )
        with self.assertRaisesRegex(ValueError, "replace an input"):
            check_outputs(Path("in.yu"), Path("film.mp4"), Path("film.movie"), film)

    def test_forward_references_repeats_and_concurrent_grids(self):
        marks = ["marks", 3, 6, [
            ["echo", 3, 3, [[5, False], [3, False]]],
            ["echo", 0, 3, [[1, False]]],
            ["rest", 1, 2, []],
        ]]
        other = ["marks", 2, 4, [["echo", 2, 2, [[2, True], [3, False]]]]]
        effects = [["pulse", 110], ["shake", 4]]
        film = manuscript(
            ["scene"], *block("on", "echo", *effects),
            *block("hits", "echo", ["pulse", 130]),
            *block("on", "rest", ["shake", 3]), *block("hits", "rest", ["shake", 3]),
            marks, perform(6, 3, 0, 5), other, ["pulse", 100],
        )
        cue, = film["cues"]
        self.assertEqual(cue["effects"][0], ["linked", "on", "echo", [], effects])
        schedule(film, None, None)
        starts, attacks, silent_start, silent_notes, regular = cue["effects"]
        self.assertEqual(hits(starts), [(0, True), (15, True)])
        self.assertEqual(hits(attacks), [(5, False), (15, True), (22, False), (25, False)])
        self.assertEqual(hits(silent_start), [(5, True)])
        self.assertEqual(hits(silent_notes), [])
        self.assertEqual(regular, ["pulse", 100])
        self.assertEqual([h["frame"] for h in cue["hits"]], [0, 25])
        self.assertEqual(cue["marks"], [marks, other])
        json.dumps(film, allow_nan=False)

    def test_hit_sound_uses_only_its_own_hits_and_accents(self):
        notes = perform(4, 2, 0)
        notes[1][3] = 0
        film = manuscript(
            ["scene"], notes, ["hit_sound", "regular.wav", 10],
            *block("hits", "rest", ["hit_sound", "silent.wav", 100]),
            *block("hits", "part", ["hit_sound", "notes.wav", 50]),
            *block("on", "part", ["hit_sound", "start.wav", 40]),
            ["marks", 2, 4, [["part", 1, 3, [[2, False], [3, True]]], ["rest", 0, 1, []]]],
        )
        takes = schedule(film, None, None)
        with patch("timeline.decode", return_value=np.ones((1, 2))) as decode, patch(
            "timeline.write_audio"
        ) as output:
            mix(film, Path(), takes, None)
        self.assertEqual(decode.call_count, 3)
        samples = output.call_args.args[1][:, 0]
        positions = np.flatnonzero(samples)
        np.testing.assert_array_equal(positions, np.array([0, 8, 15, 22]) * BLOCK)
        np.testing.assert_allclose(samples[positions], [0.065, 0.4, 0.325, 0.5])

    def test_same_page_different_cue_and_dangling_name(self):
        for reference in [block("on", "gone", ["pulse", 105]), [orb("gone")]]:
            film = manuscript(
                ["scene"], ["hold", 1, ""], ["stage"],
                ["marks", 2, 2, [["gone", 0, 2, []]]], perform(2, 2), ["hold", 1, ""],
                *reference, ["marks", 2, 2, [["solo", 0, 1, []], ["end", 1, 1, []]]],
                perform(2, 2),
            )
            with self.assertRaisesRegex(ValueError, "Scene 2.*gone.*end, solo"):
                schedule(film, None, None)
        with self.assertRaisesRegex(ValueError, "Scene 1.*gone"):
            manuscript(["scene"], *block("hits", "gone", ["pulse", 110]))

    def test_orb_restarts_under_a_tempo_ramp_and_retains_fractional_frames(self):
        film = manuscript(
            ["scene"], ["hold", 1, ""], orb("a"),
            ["tempo", 2, [[0, 4, 2, [60, 120]]]],
            ["marks", 2, 4, [["a", 2, 2, []], ["a", 0, 2, []]]],
            perform(4, 2, 0, 2), bpm=137,
        )
        schedule(film, None, None)
        cue = film["cues"][1]
        op, = cue["effects"]
        self.assertEqual(op[:-1], ["orb", [1, 2, 3], 180, 260, 36])
        self.assertEqual(len(op[-1]), 2)

        def frame(t):
            return FPS * (60 / 137 + 2 * math.log1p(t / 2)) - cue["start"]

        for i, (a, b, pan, size) in enumerate(op[-1]):
            self.assertEqual([a, b], cue["offsets"][i:i + 2])
            np.testing.assert_allclose(pan[0], [frame(i + j/8) for j in range(9)])
            np.testing.assert_allclose(pan[1], np.linspace(-100, 0, 9))
            self.assertEqual(len(size[0]), 11)
            self.assertAlmostEqual(size[0][3], frame(i + 1/3))
            self.assertEqual(size[1][3], 120)
            self.assertEqual(size[1][-1], 100)
        json.dumps(film, allow_nan=False)

    def test_orb_holds_after_curve_and_linked_hits_do_not_enable_grid_hits(self):
        music = perform(4, 2, 0)
        music[1][-1] = False
        film = manuscript(
            ["scene"], ["marks", 2, 4, [["a", 0, 4, [[0, True]]]]], music,
            *block("hits", "a", ["pulse", 105]), orb("a"),
        )
        schedule(film, None, None)
        cue, = film["cues"]
        self.assertNotIn("hits", cue)
        window, = cue["effects"][1][-1]
        self.assertEqual(window[:2], [0, 30])
        self.assertEqual(window[2], [[0, 30], [-100, 100]])
        self.assertEqual(window[3], [[0, 5, 10, 15, 30], [0, 120, 40, 100, 100]])

    def test_invalid_marks_cannot_borrow_extra_hold_time(self):
        for marks in (
            ["marks", True, 2, []], ["marks", 2, 0, []], ["marks", 0, 1, []],
            ["marks", 2, 3, []], ["marks", 16, 16, []],
            ["marks", 2, 2, [["  ", 0, 2, []]]],
            ["marks", 2, 2, [["a", 1, 2, []]]],
            ["marks", 2, 2, [["a", 0, 0, []]]],
            ["marks", 2, 2, [["a", 0, 1, [[1, True]]]]],
            ["marks", 2, 2, [["a", 1, 1, [[0, False]]]]],
            ["marks", 2, 2, [["a", 0, 2, [[0, 1]]]]],
        ):
            with self.subTest(marks=marks), self.assertRaises(ValueError):
                film = manuscript(["scene"], marks, perform(2, 2), ["hold", 8, ""])
                schedule(film, None, None)
        with self.assertRaisesRegex(ValueError, "marks need a score"):
            manuscript(["scene"], ["marks", 2, 2, []], ["hold", 1, ""])

    def test_invalid_blocks_and_orb_arguments(self):
        for ops in (
            block("hits", "", ["pulse", 101]),
            block("on", "a"), block("hits", "a"),
            block("on", "a", ["hits", "a"]),
            block("on", "a", ["scene"]),
            block("hits", "a", ["sfx", "test.wav", 100, 0]),
            block("on", "a", ["hold", 1, ""]),
            block("hits", "a", ["shake", 45]),
            [["end_mark"]], [["on", "a"], ["pulse", 110]],
        ):
            with self.subTest(ops=ops), self.assertRaises(ValueError):
                manuscript(["scene"], perform(2, 2), *ops)
        for index, value in (
            (1, " "), (2, [0, 0, 256]), (3, 361), (4, 0), (5, True), (5, 181),
            (6, [0, [0, 100]]), (6, [1, [-101, 0]]), (7, [1, [50, 201]]),
            (7, [1, [0, math.inf]]), (7, [1, [0, True]]), (7, [1, [10]]),
        ):
            item = orb("a")
            item[index] = value
            with self.subTest(item=item), self.assertRaises(ValueError):
                manuscript(["scene"], item, perform(2, 2))
