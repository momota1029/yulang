"""Continuous score timbre changes use the part's absolute sample clock."""

import unittest
from pathlib import Path

import numpy as np
from score import unpack
from synth import render_score
from test_timeline import manuscript
from timeline import BLOCK, FPS, schedule
from voices import RATE

FIRST = ["harmonics", [0.35], 0.002, 0.004, 0.3, 1]
LAST = ["harmonics", [0, 0.26, 0.12], 0.04, 0.04, 1.7, 3]


def part(sound):
    return ["score", ["perform", sound, 3, 75, 30, True], 12, [
        [1, 3, False, [[0, 440]]],
        [4, 8, False, [[7, 659.25]]],
        [9, 11, False, [[5, 587.33]]],
    ]]


class MorphTests(unittest.TestCase):
    def test_held_notes_rests_and_release_tails_follow_one_continuous_blend(self):
        bpm = 137

        def render(sound):
            film = manuscript(["scene"], ["hold", 1, ""], part(sound), bpm=bpm)
            schedule(film, Path(), None)
            return render_score(film, film["frames"] * BLOCK)

        a, b = render(FIRST), render(LAST)
        # Round the start once. Keep the duration fractional even when one
        # beat cannot be represented by an integer number of samples.
        origin = round(60 * RATE / bpm)
        frames = 2 * 60 * RATE / bpm
        mix = np.clip((np.arange(len(a)) - origin) / frames, 0, 1)[:, None]
        for first, last, left, right in [(FIRST, LAST, a, b), (LAST, FIRST, b, a)]:
            actual = render(["morph", 2, first, last])
            expected = left * (1 - mix) + right * mix
            np.testing.assert_allclose(actual, expected, atol=1e-7, rtol=0)

    def test_only_morph_notes_get_an_origin_and_each_part_restarts(self):
        sound = ["morph", 2, FIRST, LAST]
        play = part(sound)
        play[1] = ["play", sound, 69, 12, False, 3, 75, 30, True, "unused"]
        film = manuscript(
            ["scene"], ["hold", 1, ""],
            part(sound), part(FIRST), part("keys"), ["hold", 4, ""],
            play, ["hold", 4, ""], bpm=137,
        )
        schedule(film, Path(), None)
        _, first, second = film["cues"]
        for beat, cue in [(1, first), (5, second)]:
            notes = cue["notes"][:3]
            self.assertEqual(len(cue["hits"]), 3)
            self.assertEqual([n["origin"] for n in notes], [round(beat * 60 * RATE / 137)] * 3)
            self.assertLess(notes[0]["origin"], notes[0]["start"])
        for note in first["notes"][3:]:
            self.assertNotIn("origin", note)

    def test_sequence_restarts_the_blend_before_the_new_parts_leading_rest(self):
        sound = ["morph", 2, FIRST, LAST]
        first, second = part(sound), part(sound)
        second[1].append(12)
        second[2] = 24
        for event in second[3]:
            event[0] += 12
            event[1] += 12
        film = manuscript(["scene"], ["hold", 1, ""], first, second, ["hold", 9, ""])
        schedule(film, Path(), None)
        notes = film["cues"][1]["notes"]
        self.assertEqual([n["origin"] for n in notes], [24000] * 3 + [120000] * 3)
        track = render_score(film, film["frames"] * BLOCK)
        np.testing.assert_array_equal(track[24000:120000], track[120000:216000])
        for patch, origin in [(sound, True), (sound, 0.5), (sound, -1), (sound, 2),
                              (sound, 12), (FIRST, 0), ("keys", 0)]:
            invalid = part(patch)
            invalid[1].append(origin)
            with self.subTest(origin=origin, sound=patch), self.assertRaises(ValueError):
                unpack(invalid, 120, FPS)

    def test_morph_rejects_invalid_beats_or_endpoints_on_silent_parts(self):
        valid = ["morph", 2, FIRST, LAST]
        invalid = [valid[:-1], valid + [FIRST]]
        for beats in (True, 0, -1, 1.0, 0.5, "1", 10 ** 400):
            invalid.append(["morph", beats, FIRST, LAST])
        for end in ("keys", "kick", valid, [], ["harmonics", [0], 0, 0, 0, 1]):
            invalid.extend((["morph", 2, end, LAST], ["morph", 2, FIRST, end]))
        for sound in invalid:
            with self.subTest(sound=sound), self.assertRaises(ValueError):
                unpack(["score", ["perform", sound, 2, 0, 0, False], 1, []], 120, FPS)
