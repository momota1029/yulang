"""Compare the bounded implementation with the sample-by-sample recurrence."""

import unittest
from unittest.mock import patch

import numpy as np
import reverb
from score import unpack
from synth import render_score
from test_morph import FIRST, LAST
from test_score import perform
from test_timeline import manuscript
from timeline import BLOCK, FPS, schedule
from voices import RATE


def reference(dry, send):
    result = dry.copy()
    n = len(send)
    for c in (0, 1):
        x = [0.72 * float(s[c]) + 0.28 * float(s[1 - c]) for s in send]
        wet = [0.0] * n
        for delay in (1423, 1559, 1613, 1789, 1867, 1999):
            d = delay + 37 * c
            y = [0.0] * n
            for i in range(d, n):
                t = i - d
                prev = y[t - 1] if t else 0.0
                y[i] = x[t] + 0.76 * (0.65 * y[t] + 0.35 * prev)
                wet[i] += y[i]
        wet = [v * 0.23 for v in wet]
        for delay in (487, 173):
            d = delay + 23 * c
            y = [0.0] * n
            for i in range(n):
                y[i] = -0.5 * wet[i]
                if i >= d:
                    y[i] = wet[i - d] - 0.5 * wet[i] + 0.5 * y[i - d]
            wet = y
        for i, sample in enumerate(wet):
            result[i, c] = float(dry[i, c]) + sample
    return result


class ReverbTests(unittest.TestCase):
    def test_impulse_is_wet_only_and_delays_differ_by_channel(self):
        send = np.zeros((2048, 2), np.float32)
        send[0, 0] = 1
        dry = np.zeros_like(send)
        reverb.add(dry, send)
        self.assertFalse(dry[:1423].any())
        self.assertFalse(dry[:1460, 1].any())
        self.assertEqual(dry[1423, 0], np.float32(0.72 * 0.23 * 0.25))
        self.assertEqual(dry[1460, 1], np.float32(0.28 * 0.23 * 0.25))

    def test_empty_and_zero_send_preserve_dry(self):
        for n in (0, 1, 173, 1423, 1461, reverb._BLOCK, reverb._BLOCK + 1):
            dry = np.full((n, 2), 0.125, np.float32)
            reverb.add(dry, np.zeros_like(dry))
            np.testing.assert_array_equal(dry, np.float32(0.125))

    def test_dense_signal_short_final_block_and_continuity(self):
        rng = np.random.default_rng(237)
        n = 2 * reverb._BLOCK + 37
        send = rng.standard_normal((n, 2)).astype(np.float32)
        dry = rng.standard_normal((n, 2)).astype(np.float32)
        expected = reference(dry, send)
        original = send.copy()
        reverb.add(dry, send)
        np.testing.assert_array_equal(dry, expected)
        np.testing.assert_array_equal(send, original)

    def test_impulse_decays_across_silent_blocks(self):
        send = np.zeros((48000 * 2, 2), np.float32)
        send[0, 1] = 1
        dry = np.zeros_like(send)
        reverb.add(dry, send)
        energy = (dry.astype(np.float64) ** 2).reshape(4, 24000, 2).sum(axis=1)
        self.assertTrue((energy[1:] < energy[:-1]).all())
        self.assertTrue((energy[-1] > 0).all())
        self.assertTrue((energy[-1] < 1e-6 * energy[0]).all())

    def test_reject_mismatched_tracks(self):
        with self.assertRaises(ValueError):
            reverb.add(np.zeros((20, 2), np.float32), np.zeros((19, 2), np.float32))


def movie(*parts):
    film = manuscript(["scene"], *parts)
    schedule(film, None, None)
    return film


def samples(film):
    return render_score(film, film["frames"] * BLOCK)


class SendTests(unittest.TestCase):
    def test_zero_send_is_identical_to_dry_and_skips_the_bus(self):
        source = perform(4, 2, 0, 2)
        dry = movie(source)
        source[1][1] = ["reverb", 0, "keys"]
        zero = movie(source)
        self.assertEqual(dry["cues"][0]["notes"], zero["cues"][0]["notes"])
        with patch("reverb.add") as room:
            np.testing.assert_array_equal(samples(dry), samples(zero))
            room.assert_not_called()

    def test_one_bus_includes_automated_keys_reflections_and_drums(self):
        keys = perform(4, 2, 0)
        keys[1][3:5] = [["curve", 0, 1, [40, 90]], ["curve", 0, 1, [-100, 100]]]
        hat = ["score", ["perform", "hat", 2, 60, -60, False], 4, [[1, 2, False, []]]]
        expected = samples(movie(keys)) * 0.5 + samples(movie(hat)) * 0.25
        keys[1][1] = ["reverb", 50, "keys"]
        hat[1][1] = ["reverb", 25, "hat"]
        song = movie(keys, hat, perform(4, 2, 3))
        self.assertEqual([n.get("send") for n in song["cues"][0]["notes"]], [50, 25, None])
        with patch("reverb.add") as room:
            samples(song)
            room.assert_called_once()
            np.testing.assert_allclose(room.call_args.args[1], expected, atol=1e-7, rtol=0)

    def test_return_crosses_into_silent_scene_but_stops_with_the_movie(self):
        first = perform(1, 4, 0)
        first[1][1] = ["reverb", 100, "pure"]
        film = movie(first, ["scene"], perform(3, 1))
        track = samples(film)
        self.assertEqual(len(track), film["frames"] * BLOCK)
        # The dry voice ends after 0.125 s plus its 0.15 s release.
        self.assertGreater(abs(track[RATE // 3:RATE // 2]).max(), 1e-5)
        np.testing.assert_array_equal(track[-1], 0)

    def test_morph_origin_and_unwrapped_score_metadata_survive(self):
        morph = ["morph", 1, FIRST, LAST]
        for patch_sound in (FIRST, morph):
            part = perform(4, 2, 2)
            part[1][1] = patch_sound
            if patch_sound is morph:
                part[1].append(1)
            original = unpack(part, 120, FPS)
            part[1][1] = ["reverb", 37, patch_sound]
            self.assertEqual(unpack(part, 120, FPS), original)
            song = movie(part)
            note, = song["cues"][0]["notes"]
            self.assertEqual(note["send"], 37)
            self.assertEqual(note["sound"], patch_sound)
            if patch_sound is morph:
                self.assertEqual(note["origin"], RATE // 4)
            self.assertTrue(np.isfinite(samples(song)).all())

    def test_invalid_sends_rejected_even_on_silent_parts(self):
        invalid = [["reverb", n, "keys"] for n in (-1, 101, True, 30.0, "50")]
        invalid += [
            ["reverb"], ["reverb", 40], ["reverb", 20, "keys", 3],
            ["reverb", 10, False], ["reverb", 30, "unknown"],
            ["reverb", 0, ["reverb", 20, "keys"]],
        ]
        for sound in invalid:
            part = perform(1, 2)
            part[1][1] = sound
            with self.subTest(sound=sound), self.assertRaises(ValueError):
                unpack(part, 120, FPS)
