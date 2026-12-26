"""Exercise named and manuscript-defined sounds on the same score clock."""

import math
import unittest
from pathlib import Path

import numpy as np
from score import unpack
from synth import instrument, render_score
from test_timeline import manuscript
from timeline import BLOCK, FPS, schedule
from voices import RATE


class TimbreTests(unittest.TestCase):
    def test_named_instruments_are_distinct_and_stay_in_range(self):
        sounds = (
            "keys", "pluck", "bass", "pad", "reed", "pure", "pipe",
            "organ", "pulse", "tines", "glass", "wood", "strings",
        )
        samples = set()
        for sound in sounds:
            with self.subTest(sound=sound):
                unpack(["play", sound, 69, 12, False, 2, 60, 0, False, "0"], 120, FPS)
                tone = instrument(sound, 440, RATE // 4)
                self.assertTrue(np.isfinite(tone).all())
                self.assertGreater(abs(tone).max(), 0.05)
                self.assertLess(abs(tone).max(), 1)
                self.assertAlmostEqual(tone[0], 0)
                self.assertAlmostEqual(tone[-1], 0)
                samples.add(tone[:1024].tobytes())
        self.assertEqual(len(samples), len(sounds))

    def test_high_notes_leave_no_audible_folded_partials(self):
        # At 16 kHz only the fundamental and its vibrato fit the output band.
        length = RATE // 4
        frequencies = np.fft.rfftfreq(length, 1 / RATE)
        for sound in ("tines", "glass", "wood", "strings"):
            with self.subTest(sound=sound):
                tone = instrument(sound, 16000, length)[:length]
                spectrum = abs(np.fft.rfft(np.hanning(length) * tone))
                outside = spectrum[abs(frequencies - 16000) > 300]
                self.assertLess(outside.max(), 0.001 * spectrum.max())

    def test_custom_harmonics_follow_the_same_envelope_as_keys(self):
        keys = ["harmonics", [0.26, 0.073, 0.032, 0.018, 0, 0.007], 0.004, 0.34, 2.4, 1]
        for hz in (220, 16000):
            np.testing.assert_array_equal(
                instrument(keys, hz, 4800), instrument("keys", hz, 4800)
            )

    def test_chorus_averages_detuned_voices_and_filters_each_partial(self):
        t = np.arange(4800) / RATE
        sound = ["harmonics", [0.4], 0, 0, 0, 4]
        expected = sum(
            0.1 * np.sin(math.tau * 440 * 2 ** (cents / 1200) * t)
            for cents in (-6, -2, 2, 6)
        )
        np.testing.assert_allclose(instrument(sound, 440, len(t)), expected, atol=1e-12)
        # At the cutoff only the lowest of three second harmonics survives.
        sound = ["harmonics", [0, 0.6], 0, 0, 0, 3]
        expected = 0.2 * np.sin(math.tau * 23040 * 2 ** (-6 / 1200) * t)
        np.testing.assert_allclose(instrument(sound, 11520, len(t)), expected, atol=1e-12)

    def test_chorus_keeps_one_note_one_hit_and_one_marker(self):
        sound = ["harmonics", [0.2, 0.1], 0, 0, 1, 9]
        for source in (
            ["perform", sound, 2, 70, -100, True],
            ["play", sound, 60, 53, False, 2, 70, -100, True, "4"],
        ):
            with self.subTest(source=source[0]):
                part = ["score", source, 2, [[0, 1, False, [[17, 326.766]]]]]
                scene = [["scene"]]
                if source[0] == "perform":
                    lane = [[20, 40, 60], 2, [[0, 1, [[[0, 0], [1, 1]]]]]]
                    scene.append(["guide", [lane]])
                film = manuscript(*scene, part, ["hold", 1, ""])
                schedule(film, Path(), None)
                cue = film["cues"][0]
                (note,) = cue["notes"]
                self.assertEqual((note["hz"], note["step"], note["sound"]), (326.766, 17, sound))
                self.assertEqual(cue["hits"], [{"frame": 0, "accent": False}])
                if source[0] == "perform":
                    self.assertEqual(len(cue["effects"][0][2]), 1)
                samples = render_score(film, film["frames"] * BLOCK)
                self.assertTrue(samples[: RATE // 4, 0].any())
                self.assertFalse(samples[:, 1].any())
                self.assertFalse(samples[RATE // 4 :].any())

    def test_invalid_sounds_are_rejected_even_on_silent_parts(self):
        def check(sound):
            return unpack(["score", ["perform", sound, 2, 50, 0, False], 1, []], 120, FPS)

        good = ["harmonics", [1] + [0] * 63, 5, 5, 100, 9]
        check(good)
        invalid = (
            ("unknown",),
            ([], [0], [1] * 65, [1, -0.1], [1.1], [True], [math.nan], ["1"], 1),
            (-1, 5.01, True, math.inf),
            (-1, 5.01, math.nan),
            (-1, 101, math.inf),
            (0, 10, 2.0, True),
        )
        for index, values in enumerate(invalid):
            for value in values:
                sound = good.copy()
                sound[index] = value
                with self.subTest(index=index, value=value), self.assertRaises(ValueError):
                    check(sound)
        for bad in (good[:-1], good + [3], {}, "unknown"):
            with self.subTest(sound=bad), self.assertRaises(ValueError):
                check(bad)
        with self.assertRaises(ValueError):
            unpack(["score", ["perform", good, 2, 50, 0, False], 1, [[0, 1, True, []]]], 120, FPS)
