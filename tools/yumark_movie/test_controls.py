"""Score automation follows the part's beat clock throughout each release."""

import json
import unittest
from fractions import Fraction

import numpy as np
from score import arrange, unpack
from synth import instrument, render_score
from test_morph import FIRST, LAST
from voices import RATE


def part(gain=100, pan=0, sound="pure", division=2, count=4):
    return ["score", ["perform", sound, division, gain, pan, False], count, [
        [1, count, False, [[0, 440]]],
    ]]


def render(cue, length, bpm=120):
    return render_score({"bpm": bpm, "cues": [cue]}, length)


class ControlTests(unittest.TestCase):
    def test_unrounded_knots_across_leading_rest_notes_and_releases(self):
        source = part(["curve", 1, 2, [0, 100, 25]], ["curve", 0, 1, [-100, 100]],
                      division=3, count=8)
        source[3] = [[2, 3, False, [[0, 440]]], [4, 7, False, [[0, 440]]]]
        cue = {"parts": [source]}
        arrange(cue, Fraction(1), 3, 137, 30, None)
        beat = RATE * 60 / 137
        self.assertEqual(len(cue["curves"]), 2)
        np.testing.assert_allclose(cue["curves"][0][0], beat * np.array([4, 7, 10]) / 3)
        json.dumps(cue, allow_nan=False)
        length = 4 * RATE
        expected = np.zeros((length, 2))
        for a, b in [(2, 3), (4, 7)]:
            start, end = round((1 + a / 3) * beat), round((1 + b / 3) * beat)
            signal = instrument("pure", 440, end - start)
            pos = (np.arange(len(signal)) + start) / beat - 1
            level = np.interp(pos - 1 / 3, [0, 1, 2], [0, 1, 0.25])
            theta = np.minimum(1, pos) * np.pi / 2
            expected[start:start + len(signal)] += (
                signal * level
            )[:, None] * np.column_stack((np.cos(theta), np.sin(theta)))
        np.testing.assert_allclose(render(cue, length, 137), expected, atol=2e-8, rtol=0)

    def test_crossed_echo_uses_the_original_position(self):
        source = part(80, ["curve", 1, 1, [-100, 100]], "keys")
        cue = {"parts": [source]}
        arrange(cue, 0, 2, 120, 30, None)
        start = RATE // 4
        signal = instrument("keys", 440, 3 * RATE // 4)
        theta = np.minimum(1, np.arange(len(signal)) / (RATE / 2)) * np.pi / 2
        direct = (0.8 * signal)[:, None] * np.column_stack((np.cos(theta), np.sin(theta)))
        expected = np.zeros((2 * RATE, 2))
        expected[start:start + len(signal)] = direct
        for delay, amount in [(0.071, 0.095), (0.127, 0.065)]:
            at = start + round(delay * RATE)
            expected[at:at + len(signal)] += amount * direct[:, ::-1]
        np.testing.assert_allclose(render(cue, len(expected)), expected, atol=3e-8, rtol=0)

    def test_sequence_restarts_gain_before_each_attack(self):
        def sequence(origin):
            source = part(["curve", origin, 1, [0, 150]], count=origin + 4)
            source[3][0][0] = origin + 1
            source[3][0][1] = origin + 2
            return source

        cue = {"parts": [sequence(0), sequence(4)]}
        arrange(cue, 0, 4, 120, 30, None)
        track = render(cue, 2 * RATE)
        self.assertGreater(abs(track).max(), 0.1)
        np.testing.assert_array_equal(track[:RATE], track[RATE:])

    def test_constant_curves_keep_drum_accents_and_clip_the_tail(self):
        def drum(gain, pan):
            source = ["drum", "kick", 2, gain, pan, False, "X..x"]
            cue = {"parts": [source]}
            arrange(cue, 0, 2, 120, 30, None)
            return render(cue, RATE)

        np.testing.assert_allclose(
            drum(["curve", 0, 1, [80, 80]], ["curve", 0, 1, [17, 17]]),
            drum(80, 17), atol=1e-7, rtol=0,
        )

    def test_tempo_knots_preserve_breaks_and_blend_to_the_end_of_the_release(self):
        tempo = ["tempo", 3, [[2, 2, 1, [90, 90]]]]

        def seconds(t):
            slow = max(0, min(t - Fraction(2, 3), Fraction(2, 3)))
            return Fraction(1, 7) + t / 2 + slow / 6

        sound = ["morph", 2, FIRST, LAST]
        source = part(["curve", 1, 2, [0, 40, 20, 120, 60, 200]], 0, sound, 3, 5)
        source[1].append(2)
        source[3][0][0] = 2
        cue = {"parts": [source]}
        arrange(cue, 0, 2, 120, 30, None, seconds=seconds, tempo=tempo)
        note, = cue["notes"]
        start = round(seconds(Fraction(2, 3)) * RATE)
        stop = round(seconds(Fraction(5, 3)) * RATE)
        self.assertEqual((note["start"], note["end"], note["origin"]), (start, stop, start))

        # Relative to the gain's own origin, keep the off-grid tempo boundary,
        # three authored bends, the cut, and only the final point past the cut.
        beats = sorted([i / 8 for i in range(11)] + [1 / 3, 0.4, 0.8, 1.2, 4 / 3, 2])
        gain_times = [float(seconds(b + 1 / 3) * RATE) for b in beats]
        levels = np.interp(beats, np.linspace(0, 2, 6), source[1][3][3])
        np.testing.assert_allclose(cue["curves"][note["gain"]["curve"]], [gain_times, levels])
        steps = sorted([i / 8 for i in range(9)] + [2 / 3, 2])
        morph_times = [float(seconds(b + 2 / 3) * RATE) for b in steps]
        a, b = [instrument(t, 440, stop - start) for t in (FIRST, LAST)]
        positions = start + np.arange(len(b))
        mix = np.interp(positions, morph_times, np.array(steps) / 2)
        level = np.interp(positions, gain_times, levels) / 100
        signal = np.pad(a, (0, len(b) - len(a))) * (1 - mix) + b * mix
        track = render(cue, 2 * RATE)
        np.testing.assert_allclose(track[positions, 0], signal * level / np.sqrt(2),
                                   atol=2e-8, rtol=0)

    def test_validation_including_silent_parts_and_unordered_events(self):
        for bad in (False, 10.0, ["curve", 0, 1, [1]], ["curve", 0, 1, [1, False]],
                    ["curve", 0, 1, [0, np.nan]], ["curve", 0, 1, [1, np.inf]],
                    ["curve", 0, 1, [-101, 201]], ["curve", 4, 1, [1, 2]],
                    ["curve", False, 1, [1, 2]], ["curve", 0, 0, [1, 2]],
                    ["curve", 0, 1.0, [1, 2]]):
            for source in (part(gain=bad), part(pan=bad)):
                source[3] = []
                with self.subTest(source=source), self.assertRaises(ValueError):
                    unpack(source, 120, 30)
        source = part(gain=["curve", 2, 1, [0, 100]])
        source[3].insert(0, [3, 4, False, [[0, 440]]])
        with self.assertRaisesRegex(ValueError, "first attack"):
            unpack(source, 120, 30)

    def test_long_curve_expands_only_to_part_boundary(self):
        source = part(["curve", 0, 10**12, [0, 200]])
        tempo = ["tempo", 2, [[0, 4, 2, [120, 120]]]]
        cue = {"parts": [source]}
        arrange(cue, 0, 2, 120, 30, None, seconds=lambda t: t / 2, tempo=tempo)
        self.assertEqual(len(cue["curves"][0][0]), 18)
        arrange(cue, 0, 2, 120, 30, None, seconds=lambda t: t / 2, tempo=tempo)
        self.assertEqual(len(cue["curves"]), 1)
        source[2] = 10**12
        with self.assertRaisesRegex(ValueError, "too long"):
            arrange(cue, 0, 10**12, 120, 30, None, seconds=lambda t: t / 2, tempo=tempo)
