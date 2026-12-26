"""Cast declarations, pose selection and cache inputs."""

import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import cairocffi as cairo
from movie import check_outputs
from performer import Performer
from PIL import Image
from test_timeline import manuscript


class PortraitTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.files = ["base.png", "talk.png", "blink.png"]
        for name, color in zip(self.files, ("red", "blue", "white"), strict=True):
            Image.new("RGBA", (20, 30), color).save(self.root / name)

    def cast(self, poses):
        digest = hashlib.sha256()
        player = Performer(None, True, False, poses, self.root, digest)
        return player, digest.hexdigest()

    def test_cache_follows_pose_bytes_and_role(self):
        _, first = self.cast({2: self.files})
        self.assertNotEqual(first, self.cast({3: self.files})[1])
        self.assertNotEqual(first, self.cast({2: list(reversed(self.files))})[1])
        Image.new("RGBA", (20, 30), "yellow").save(self.root / "talk.png")
        self.assertNotEqual(first, self.cast({2: self.files})[1])

    def test_talk_and_blink_switch_the_speaker(self):
        player, _ = self.cast({2: self.files})
        player.prepare("", 2)

        def screen(t, mouth):
            image = cairo.ImageSurface(cairo.FORMAT_ARGB32, 1280, 720)
            player.paint(cairo.Context(image), t, 0, mouth, 0)
            return int.from_bytes(
                image.get_data()[4 * (400 * 1280 + 154) : 4 * (400 * 1280 + 155)],
                "little",
            )

        self.assertEqual(screen(0, 0), 0xFFFF0000)
        self.assertEqual(screen(0, 1), 0xFF0000FF)
        self.assertEqual(screen(2.4, 1), 0xFFFFFFFF)
        player.prepare("", 3)
        self.assertEqual(screen(0, 1), 0xFFFF0000)

    def test_oversized_input_names_the_source_before_rendering(self):
        with (
            patch.object(Image, "MAX_IMAGE_PIXELS", 200),
            self.assertRaisesRegex(ValueError, "base.png"),
        ):
            self.cast({3: self.files})

    def test_bad_inputs(self):
        Image.new("RGB", (32, 64)).save(self.root / "blink.png")
        with self.assertRaisesRegex(ValueError, "same dimensions"):
            self.cast({3: self.files})
        Image.new("RGB", (20, 30)).save(self.root / "blink.png", format="JPEG")
        with self.assertRaisesRegex(ValueError, "PNG"):
            self.cast({3: self.files})
        portrait = ["portrait", 3, "p.png", "film.movie/score.wav", ""]
        for commands in (
            [portrait, portrait, ["scene"]],
            [["scene"], portrait],
            [["duo"], ["duo"], ["scene"]],
        ):
            with self.assertRaisesRegex(ValueError, "before scenes"):
                manuscript(*commands, ["hold", 1, ""])
        with self.assertRaisesRegex(ValueError, "replace an input"):
            check_outputs(
                self.root / "source.yu",
                self.root / "film.mp4",
                self.root / "film.movie",
                manuscript(portrait, ["scene"], ["hold", 1, ""]),
                ("score.wav",),
            )
