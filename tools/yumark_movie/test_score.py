"""Tuning, waveform and frame-clock regressions for a manuscript score."""

import tempfile
import unittest
from pathlib import Path

import numpy as np
from movie import SIDECARS, check_outputs
from score import pitch
from test_timeline import FakeVoice, manuscript
from timeline import BLOCK, FPS, mix, schedule
from voices import RATE, decode


def line(text, division=2, edo=53):
    return ["play", "reed", 60, edo, False, division, 74, 0, True, text]


class ScoreTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_tonic_ratio_targets_and_raw_steps(self):
        self.assertEqual(pitch(0, 69, 53), (0, 440))
        for i in range(-18, 19):
            self.assertEqual(pitch(i, 60, 12)[0], i)
        self.assertEqual(
            [pitch(i, 60, 53)[0] for i in (-5, 0, 4, 7, 12)], [-22, 0, 17, 31, 53]
        )
        self.assertAlmostEqual(pitch(4, 60, 53)[1], 326.76608196, 6)
        self.assertEqual(pitch(17, 60, 53, True), pitch(4, 60, 53))
        self.assertNotEqual(pitch(18, 60, 53, True), pitch(4, 60, 53))

    def test_reed_has_expected_sounding_pitch_and_no_mouth_motion(self):
        film = manuscript(["scene"], line("4 - - - - - - -"), ["hold", 4, ""])
        takes = schedule(film, self.root, None)
        path = self.root / "mix.wav"
        mouth = mix(film, self.root, takes, path)
        self.assertFalse(mouth.any())
        samples = decode(path, 2)[:, 0]
        self.assertEqual(len(samples), 2 * RATE)
        spectrum = abs(np.fft.rfft(np.hanning(len(samples)) * samples, n=RATE * 8))
        self.assertAlmostEqual(np.argmax(spectrum) / 8, 326.766, delta=0.064)

    def test_attack_union_and_independent_release(self):
        film = manuscript(
            ["scene"],
            line("0,4,7 - . 4"),
            ["drum", "kick", 4, 60, 0, True, "X... x..."],
            ["hold", 2, ""],
        )
        schedule(film, self.root, None)
        cue = film["cues"][0]
        self.assertEqual(
            [(h["frame"], h["accent"]) for h in cue["hits"]],
            [(0, True), (15, False), (22, False)],
        )
        self.assertEqual([n["end"] for n in cue["notes"][:3]], [RATE // 2] * 3)

    def test_fractional_notes_after_extended_speech(self):
        film = manuscript(
            ["scene"],
            ["speak", 3, 1, 108, "x", ""],
            line("0 4 7 " * 32, 3),
            ["hold", 32, ""],
            bpm=137,
        )
        schedule(film, self.root, FakeVoice(RATE))
        before, cue = film["cues"]
        self.assertEqual(before["beats"], 3)
        for i, (note, hit) in enumerate(zip(cue["notes"], cue["hits"], strict=True)):
            self.assertEqual(note["start"], round((9 + i) * 20 * RATE / 137))
            self.assertEqual(
                hit["frame"] + cue["start"], round((9 + i) * 20 * FPS / 137)
            )

    def test_score_excludes_voice_and_has_deterministic_percussion(self):
        film = manuscript(
            ["scene"],
            ["drum", "snare", 4, 70, -100, False, "X..x"],
            ["speak", 2, 1, 115, "x", ""],
        )
        takes = schedule(film, self.root, FakeVoice(4 * BLOCK))
        takes[0][::2] *= -1
        path, score = self.root / "mix.wav", self.root / "score.wav"
        mix(film, self.root, takes, path, score)
        data = decode(score, 2)
        self.assertTrue(data[:, 0].any())
        self.assertFalse(data[:, 1].any())
        self.assertTrue(decode(path, 2)[:, 1].any())
        before = score.read_bytes()
        mix(film, self.root, takes, path, score)
        self.assertEqual(before, score.read_bytes())

    def test_errors(self):
        for part in (
            line(""),
            line("2 3 4"),
            line("2,,4"),
            line("-"),
            line(". -"),
            line("200"),
            line("0", edo=0),
            line("0", division=16),
            ["drum", "kick", 4, 55, 0, False, "oops"],
        ):
            with self.subTest(part=part), self.assertRaises(ValueError):
                schedule(manuscript(["scene"], part, ["hold", 1, ""]), self.root, None)
        with self.assertRaisesRegex(ValueError, "one hit source"):
            schedule(
                manuscript(["scene"], line("0"), ["rhythm", 1, "x"]), self.root, None
            )
        with self.assertRaises(ValueError):
            manuscript(["scene"], ["hold", 1, ""], line("0"))
        with self.assertRaisesRegex(ValueError, "replace an input"):
            check_outputs(
                self.root / "in.yu",
                self.root / "audio.mp4",
                self.root / "audio.movie",
                manuscript(
                    ["music", "audio.movie/score.wav", 80, 0],
                    ["scene"],
                    line("4"),
                    ["hold", 1, ""],
                ),
                (*SIDECARS, "score.wav"),
            )
