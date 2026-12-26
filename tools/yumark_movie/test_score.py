"""Tuning, waveform and frame-clock regressions for a manuscript score."""

import json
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


def perform(count, division, *starts):
    events = [[i, i + 1, False, [[0, 440]]] for i in starts]
    return ["score", ["perform", "keys", division, 70, 0, True], count, events]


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

    def test_compiled_score_uses_sounding_notes_on_the_same_absolute_clock(self):
        def cue(*parts):
            film = manuscript(
                ["scene"], ["speak", 3, 1, 108, "x", ""], *parts, ["hold", 2, ""],
                bpm=137,
            )
            schedule(film, self.root, FakeVoice(RATE))
            return film["cues"][1]

        raw = line("0,4 - . 7 . .", division=3)
        drum = ["drum", "kick", 3, 60, 0, True, "X...x."]
        old = cue(raw, drum)
        # Deliberately change the metadata. Neither source may be parsed again.
        chord = [[0, 261.6255653005986], [17, 326.7660819573054]]
        notes = [[0, 2, False, chord], [3, 4, False, [[31, 392.42288668530125]]]]
        hits = [[0, 1, True, []], [4, 5, False, []]]
        new = cue(
            ["score", raw[:-1] + ["unused"], 6, notes],
            ["score", drum[:-1] + ["unused"], 6, hits],
        )
        self.assertEqual(new["hits"], old["hits"])
        for a, b in zip(old["notes"], new["notes"], strict=True):
            self.assertAlmostEqual(a.pop("hz", 0), b.pop("hz", 0), places=9)
            self.assertEqual(a, b)

    def test_compiled_event_must_fit_its_part_and_instrument(self):
        source = ["perform", "keys", 2, 70, 0, True]
        for event in (
            [0.5, 1, False, [[0, 440]]],
            [0, 3, False, [[0, 440]]],
            [0, 1, False, []],
            [0, 1, False, [[0, 0]]],
        ):
            with self.subTest(event=event), self.assertRaises(ValueError):
                part = ["score", source, 2, [event]]
                schedule(manuscript(["scene"], part, ["hold", 1, ""]), self.root, None)

    def test_performance_ends_at_longest_part_including_rests(self):
        film = manuscript(
            ["scene"], ["chapter", "A"], perform(5, 4, 0), perform(3, 2, 1),
            ["stage"], perform(1, 2), line(". . . . .", division=3),
            ["scene"], perform(2, 3),
        )
        schedule(film, self.root, None)
        first, second, last = film["cues"]
        self.assertEqual([c["end"] for c in film["cues"]], [23, 48, 58])
        self.assertEqual(first["effects"], [["chapter", "A"]])
        self.assertEqual([h["frame"] for h in first["hits"]], [0, 8])
        self.assertEqual(second["effects"], [["cover"]])
        self.assertEqual(last["effects"], [])
        self.assertEqual(last["notes"], [])
        json.dumps(film)

    def test_implicit_scores_share_the_absolute_subdivision_clock(self):
        film = manuscript(
            ["scene"], perform(1, 10, 0),
            ["scene"], perform(3, 15, 0, 1),
            ["scene"], perform(1, 15, 0),
        )
        schedule(film, self.root, None)
        self.assertEqual([c["end"] for c in film["cues"]], [2, 5, 6])
        middle = film["cues"][1]
        self.assertEqual([h["frame"] for h in middle["hits"]], [0, 1])
        self.assertEqual([n["start"] for n in middle["notes"]], [2400, 4000])

    def test_score_guide_keeps_voice_clocks_separate_across_rests(self):
        stroke = [[0, 1], [2, 3]]
        first = [[200, 100, 50], 5, [[0, 1, [stroke]], [2, 3, [stroke]]]]
        second = [[30, 50, 70], 5, [[2, 4, [stroke, stroke]]]]
        chord = perform(5, 4)
        chord[3] = [[2, 4, False, [[0, 440], [7, 660]]]]
        film = manuscript(
            ["scene"], perform(1, 10),
            ["stage"], ["guide", [first, second]], ["hold", 1, ""],
            perform(5, 4, 0, 2), chord,
            ["scene"], perform(1, 2, 0),
        )
        schedule(film, self.root, None)
        _, still, active, last = film["cues"]
        self.assertEqual(still["effects"], [["cover"]])
        self.assertEqual(last["effects"], [])
        cover, top, bottom = active["effects"]
        self.assertEqual(cover, ["cover"])
        self.assertEqual(top[2], [[0, 3, [stroke]], [7, 11, [stroke]]])
        self.assertEqual(bottom[2], [[7, 15, [stroke, stroke]]])
        self.assertEqual([hit["frame"] for hit in active["hits"]], [0, 7])

    def test_score_guide_checks_boundaries_and_coordinates(self):
        for track in ([[1, 2]], [[1, 2], [3, "x"]]):
            lane = [[20, 40, 60], 2, [[0, 1, [track]]]]
            with self.assertRaisesRegex(ValueError, "marker"):
                film = manuscript(["stage"], ["guide", [lane]], perform(2, 2, 0))
                schedule(film, self.root, None)
        with self.assertRaisesRegex(ValueError, "boundaries"):
            film = manuscript(["stage"], ["guide", [lane]], perform(2, 2, 1))
            schedule(film, self.root, None)

    def test_explicit_timing_still_controls_perform(self):
        film = manuscript(
            ["scene"], perform(1, 3, 0), ["hold", 2, "caption"], perform(4, 2, 3)
        )
        schedule(film, self.root, None)
        first, second = film["cues"]
        self.assertEqual(first["end"], 30)
        self.assertEqual(first["caption"], "caption")
        self.assertEqual(second["end"], 60)
        self.assertEqual(second["hits"][0]["frame"], 22)
        short = manuscript(["scene"], perform(3, 2, 0), ["hold", 1, ""])
        with self.assertRaisesRegex(ValueError, "part longer than cue"):
            schedule(short, self.root, None)
        for part in (
            ["score", line("0"), 1, []],
            ["drum", "kick", 2, 60, 0, True, "x"],
        ):
            with self.subTest(part=part), self.assertRaisesRegex(ValueError, "timed cue"):
                manuscript(["scene"], part)

    def test_implicit_score_checks_its_grid_before_expanding_beats(self):
        for count, division in ((0, 2), (-1, 2), (1, 0), (1, 16), (10**500, 1)):
            with self.subTest(division=division, count=count), self.assertRaises(
                ValueError
            ):
                film = manuscript(["scene"], perform(count, division))
                schedule(film, self.root, None)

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
