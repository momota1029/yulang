"""Exercise the edit clock without a speech model, video encoder or network."""

import json
import tempfile
import unittest
import wave
from pathlib import Path

import numpy as np
from movie import check_outputs
from timeline import BLOCK, FPS, PREFIX, mix, parse, schedule, subtitles
from voices import RATE, decode


class FakeVoice:
    def __init__(self, samples):
        self.samples = samples

    def speak(self, actor, text, speed):
        return np.ones(self.samples, np.float32) * 0.3


def manuscript(*items, bpm=120):
    return parse(
        "\n".join(PREFIX + json.dumps(row) for row in [["movie", bpm, True], *items])
    )


class ClockTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_longer_reading_moves_subtitles_and_never_truncates_voice(self):
        for samples, beats in [(13 * BLOCK, 1), (13 * BLOCK + 1, 2), (RATE, 3)]:
            film = manuscript(
                ["scene"],
                ["speak", 3, 1, 108, "1", "いち"],
                ["hold", 2, ""],
                ["scene"],
                ["hold", 1, "後"],
            )
            schedule(film, self.root, FakeVoice(samples))
            first, rest, last = film["cues"]
            self.assertEqual(first["beats"], beats)
            self.assertGreaterEqual(first["end"] * BLOCK, samples + 2 * BLOCK)
            self.assertEqual(first["end"], rest["start"])
            self.assertEqual(last["start"], (beats + 2) * 15)
            self.assertIn("\n2\n", subtitles(film))
            self.assertEqual(film["credits"], ["VOICEVOX:ずんだもん"])

    def test_fractional_beat_rounds_once_and_sound_follows_same_frame(self):
        with wave.open(str(self.root / "tap.wav"), "wb") as audio:
            audio.setparams((1, 2, RATE, 0, "NONE", ""))
            audio.writeframes(b"\x00\x40" * 48)
        film = manuscript(
            ["scene"],
            ["sfx", "tap.wav", 100, 1],
            ["hold", 4, ""],
            *(["hold", 1, ""] for _ in range(20)),
            bpm=137,
        )
        takes = schedule(film, self.root, None)
        self.assertEqual(film["frames"], round(24 * 60 * FPS / 137))
        self.assertEqual(film["cues"][0]["offsets"], [0, 13, 26, 39, 53])
        mix(film, self.root, takes, self.root / "test.wav")
        track = decode(self.root / "test.wav", 2)
        self.assertEqual(np.flatnonzero(track[:, 0])[0], 13 * BLOCK)
        self.assertEqual(len(track), film["frames"] * BLOCK)

    def test_per_word_clock_and_overlong_words(self):
        film = manuscript(["scene"], ["chant", 2, 118, ["いち", "に"], "1、2"])
        data = schedule(film, self.root, FakeVoice(4000))[0]
        self.assertTrue(data[300] and data[15 * BLOCK + 300])
        self.assertFalse(data[14 * BLOCK])
        with self.assertRaisesRegex(ValueError, "does not fit"):
            schedule(film, self.root, FakeVoice(RATE))

    def test_empty_scene_or_dangling_direction(self):
        for rows in [
            [["hold", 1, ""]],
            [["scene"], ["scene"], ["hold", 1, ""]],
            [["scene"], ["hold", 1, ""], ["wipe", 1]],
            [["scene"], ["speak", 99, 1, 100, "x", ""]],
            [["scene"], ["hold", 0, ""]],
            [["scene"], ["trace", [0, 0, 0], 1, 0, 1, []], ["hold", 1, ""]],
        ]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                manuscript(*rows)

    def test_sidecars_cannot_replace_takes(self):
        for rows in [
            [["music", "film.movie/mix.wav", 50, 0], ["scene"], ["hold", 1, ""]],
            [["scene"], ["clip", 0, 1, "film.movie/mix.wav", ""]],
            [["scene"], ["sfx", "film.movie/mix.wav", 50, 0], ["hold", 1, ""]],
        ]:
            with (
                self.subTest(rows=rows),
                self.assertRaisesRegex(ValueError, "replace an input"),
            ):
                check_outputs(
                    self.root / "in.yu",
                    self.root / "film.mp4",
                    self.root / "film.movie",
                    manuscript(*rows),
                )
