"""One set of local hit frames for pictures, samples and cut boundaries."""

import tempfile
import unittest
import wave
from pathlib import Path

import numpy as np
from movie import check_outputs
from test_timeline import manuscript
from timeline import BLOCK, mix, schedule
from voices import RATE, decode


class RhythmTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def taps(self, frames, positions):
        data = np.zeros(frames, dtype="<i2")
        data[positions] = 16384
        with wave.open(str(self.root / "tap.wav"), "wb") as wav:
            wav.setparams((1, 2, RATE, 0, "NONE", ""))
            wav.writeframes(data.tobytes())

    def render(self, film):
        takes = schedule(film, self.root, None)
        env = mix(film, self.root, takes, self.root / "test.wav")
        self.assertEqual(len(env), film["frames"])
        return [[hit["frame"] for hit in c["hits"]] for c in film["cues"]]

    def test_triplets_and_sample_levels(self):
        self.taps(1, [0])
        film = manuscript(
            ["stage"], ["hit_sound", "tap.wav", 60], ["rhythm", 3, "X.x x.x | X.. x.."]
        )
        expected = [0, 10, 15, 25, 30, 45]
        self.assertEqual(self.render(film), [expected])
        self.assertEqual(film["frames"], 60)
        audio = decode(self.root / "test.wav", 1)[:, 0]
        np.testing.assert_array_equal(np.flatnonzero(audio), np.array(expected) * BLOCK)
        self.assertGreater(audio[0], audio[10 * BLOCK])
        self.assertEqual(audio[0], audio[30 * BLOCK])

    def test_mixed_divisions_on_half_frame_ties(self):
        film = manuscript(
            ["scene"], ["rhythm", 10, "x"], ["rhythm", 15, "XX."], ["rhythm", 15, "x"]
        )
        self.assertEqual(self.render(film), [[0], [0, 1], [0]])
        self.assertEqual([c["end"] for c in film["cues"]], [2, 5, 6])

    def test_quarter_beat_cuts_share_an_absolute_clock(self):
        film = manuscript(["stage"], *(["rhythm", 4, "X"] for _ in range(548)), bpm=137)
        schedule(film, self.root, None)
        self.assertEqual(film["frames"], 1800)
        for cue in film["cues"]:
            self.assertIn(cue["end"] - cue["start"], (3, 4))

    def test_loop_delay_and_effect_sound_excluded(self):
        self.taps(RATE // 2, [0])
        film = manuscript(
            ["music", "tap.wav", 80, 100],
            ["scene"],
            ["sfx", "tap.wav", 100, 0],
            ["listen", 1, 100, 50],
            ["listen", 1, 100, 50],
        )
        self.assertEqual(self.render(film), [[3], [3]])

    def test_attack_just_before_cut_stays_in_first_cue(self):
        self.taps(RATE, [23520])
        film = manuscript(
            ["music", "tap.wav", 80, 0],
            ["stage"],
            ["listen", 1, 100, 50],
            ["listen", 1, 100, 50],
        )
        self.assertEqual(self.render(film), [[14], []])

    def test_invalid_patterns_and_missing_music(self):
        for pattern in [
            ["rhythm", 4, "| "],
            ["rhythm", 4, "o"],
            ["rhythm", 0, "X"],
            ["rhythm", 16, "X"],
            ["listen", 1, 0, 70],
            ["listen", 1, 100, 101],
        ]:
            with self.subTest(pattern=pattern), self.assertRaises(ValueError):
                manuscript(["scene"], pattern)
        with self.assertRaisesRegex(ValueError, "needs music"):
            self.render(manuscript(["stage"], ["listen", 1, 100, 50]))

    def test_hit_sound_cannot_be_replaced_by_final_mix(self):
        film = manuscript(
            ["scene"], ["hit_sound", "film.movie/mix.wav", 70], ["rhythm", 4, "x"]
        )
        with self.assertRaisesRegex(ValueError, "replace an input"):
            check_outputs(
                self.root / "in.yu",
                self.root / "film.mp4",
                self.root / "film.movie",
                film,
            )
