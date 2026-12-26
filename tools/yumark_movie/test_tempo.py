"""Check a shared beat clock across score voices, images and speech."""

import json
import math
import unittest
from unittest.mock import Mock
from fractions import Fraction

from tempo import Tempo
from render import markers
from test_score import perform
from test_timeline import FakeVoice, manuscript
from timeline import BLOCK, FPS, schedule, subtitles
from voices import RATE


def ramp(*values, beats=2):
    return ["tempo", 1, [[0, beats, beats, list(values)]]]


class TempoTests(unittest.TestCase):
    def test_held_marker_crosses_the_middle_with_the_accompanying_note(self):
        lane = [[1, 2, 3], 2, [[0, 2, [[[0, 0], [20000, 0]]]]]]
        held = perform(2, 1, 0)
        held[3][0][1] = 2
        film = manuscript(["stage"], ["guide", [lane]], ramp(60, 120), held)
        schedule(film, None, None)
        cue = film["cues"][0]
        canvas = Mock()
        middle = cue["offsets"][1]
        self.assertNotEqual(middle, cue["end"] / 2)
        markers(canvas, cue["effects"][-1], middle)
        self.assertEqual(canvas.arc.call_args.args[:2], (100, 0))

    def test_ramp_sets_notes_hits_guides_caption_and_next_cue(self):
        stroke = [[0, 0], [1, 1]]
        lane = [[1, 2, 3], 4, [[i, i + 1, [stroke]] for i in range(4)]]
        film = manuscript(
            ["scene"], ["hold", 1, "A"],
            ["stage"], ["guide", [lane]],
            ramp(60, 120), perform(4, 2, *range(4)), ["hold", 2, "B"],
            ["scene"], perform(2, 1, 0, 1), ["hold", 2, "C"], bpm=137,
        )
        schedule(film, None, None)
        first, cue, last = film["cues"]
        # Integral from beat zero to beat x is 2 ln(1 + x/2) seconds.
        times = [60 / 137 + 2 * math.log(1 + i / 4) for i in range(5)]
        frames = [round(t * FPS) - first["end"] for t in times]
        self.assertEqual(cue["offsets"], frames[::2])
        self.assertEqual([h["frame"] for h in cue["hits"]], frames[:-1])
        self.assertEqual(
            [window[:2] for window in cue["effects"][-1][2]],
            [[a, b] for a, b in zip(frames, frames[1:])],
        )
        notes = cue["notes"] + last["notes"]
        times += [times[-1] + i * 60 / 137 for i in (1, 2)]
        self.assertEqual([n["start"] for n in notes], [round(t * RATE) for t in times[:-1]])
        self.assertEqual([n["end"] for n in notes], [round(t * RATE) for t in times[1:]])
        self.assertEqual(last["start"], cue["end"])
        self.assertEqual(film["frames"], round(times[-1] * FPS))
        self.assertIn("00:00:00,433 --> 00:00:01,833\nB", subtitles(film))
        json.dumps(film)

    def test_gaps_truncation_plateau_and_tail(self):
        clock = Tempo(
            ["tempo", 2, [[1, 1, 2, [60, 120, 450]], [3, 4, 1, [90, 60]]]],
            120, 4, FPS,
        )
        self.assertEqual(clock.peak, 120)
        self.assertAlmostEqual(clock.seconds(1), 0.25 + math.log(1.5))
        t = 0.5 + math.log(1.5) + 2 * math.log(1.5)
        self.assertAlmostEqual(clock.seconds(2.5), t)
        self.assertAlmostEqual(clock.seconds(3.5), t + 1)
        self.assertAlmostEqual(clock.seconds(5), t + 1.75)

    def test_tempo_uses_half_up_for_whole_film_and_preserves_exact_base(self):
        clock = Tempo(ramp(144.0, 144.0, 144.0), 144, 2, FPS)
        self.assertEqual(clock.seconds(Fraction(3, 2)), Fraction(5, 8))
        self.assertIsInstance(clock.seconds(2), Fraction)
        film = manuscript(
            ["scene"], ["hold", 1, ""], ramp(144, 144), perform(2, 1), bpm=144
        )
        schedule(film, None, None)
        self.assertEqual([cue["end"] for cue in film["cues"]], [13, 38])

    def test_speech_extends_only_when_needed_and_chant_follows_the_ramp(self):
        for samples, beats in ((28 * BLOCK, 1), (28 * BLOCK + 1, 2)):
            film = manuscript(
                ["scene"], ramp(60, 60, beats=1), perform(1, 1),
                ["speak", 3, 1, 100, "A", ""], ["hold", 1, "B"]
            )
            schedule(film, None, FakeVoice(samples))
            self.assertEqual(film["cues"][0]["beats"], beats)
            self.assertEqual(film["frames"], 30 + 15 * beats)
        film = manuscript(
            ["scene"], ramp(60, 120), perform(2, 1),
            ["chant", 3, 100, ["A", "B"], "AB"],
        )
        data = schedule(film, None, FakeVoice(4000))[0]
        self.assertTrue(data[24 * BLOCK + 300])
        self.assertFalse(data[23 * BLOCK])

    def test_only_reached_tempos_limit_the_grid(self):
        slow = ["tempo", 4, [[0, 4, 4, [60, 600]]]]
        part = perform(8, 8, 1)
        part[1][-1] = False
        film = manuscript(["scene"], slow, part, ["rhythm", 8, "xxxxxxxx"], bpm=600)
        schedule(film, None, None)
        hits = film["cues"][0]["hits"]
        self.assertEqual(len(hits), 8)
        self.assertEqual(hits[1]["frame"], round(30 * math.log1p(2.25 / 8) / 2.25))
        fifth = perform(1, 5, 0)
        fifth[1][-1] = False
        # 1/5 rounds up in binary. It still ends exactly at the tempo boundary.
        film = manuscript(
            ["scene"], ["tempo", 5, [[0, 1, 1, [60, 60]]]], fifth,
            ["rhythm", 5, "x"], bpm=600,
        )
        schedule(film, None, None)
        self.assertEqual(film["frames"], 6)
        for rows in (
            [slow, perform(9, 8)],
            [slow, part, ["rhythm", 8, "xxxxxxxxx"]],
            [ramp(60, 500), perform(8, 4)],
            [["tempo", 4, [[0, 4, 1, [60, 500]]]], perform(1, 1)],
        ):
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, "one frame"):
                schedule(manuscript(["scene"], *rows, bpm=600), None, None)

    def test_guard_against_impossible_durations_before_converting_to_float(self):
        huge = 10**500
        for rows in (
            [ramp(60, 120, beats=huge), perform(huge, 1), ["hold", 1, ""]],
            [ramp(60, 120), perform(2, 1), ["hold", huge, ""]],
        ):
            with self.assertRaisesRegex(ValueError, "too long"):
                schedule(manuscript(["scene"], *rows), None, None)

    def test_bad_commands_do_not_leak_across_cues(self):
        part, tempo = perform(2, 1), ramp(60, 120)
        for rows in (
            [tempo], [tempo, ["scene"], part], [tempo, ["hold", 2, ""]],
            [tempo, tempo, part], [part, tempo],
            [ramp(60, 120, beats=3), part, ["hold", 4, ""]],
            [["tempo", 1, [[0, 2, 1, [60, 60]], [1, 1, 1, [90, 90]]]], part],
            [["tempo", 0, []], part], [["tempo", False, []], part],
            [["tempo", 1, []], part], [ramp(60), part],
            [ramp(60, 0), part], [ramp(601, 60), part], [ramp(True, 60), part],
            [ramp(math.nan, 120), part], [ramp(100, math.inf), part],
            [["tempo", 1, [[-1, 1, 1, [60, 60]]]], part],
            [["tempo", 1, [[0, 0, 1, [60, 60]]]], part],
            [["tempo", 1, [[0, 2, 0.5, [60, 60]]]], part],
        ):
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, "tempo"):
                schedule(manuscript(["scene"], *rows), None, None)
