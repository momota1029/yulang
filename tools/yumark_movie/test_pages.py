"""Check the Poppler stream and cue cache independently of installed media tools."""

import hashlib
import io
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch

from PIL import Image

from render import _Page, export

HEADER = b"P6\n1280 720\n255\n"
AREA = 1280 * 720


def cue(page, frame):
    return {
        "page": page, "start": frame, "end": frame + 1, "offsets": [0, 1],
        "beats": 1, "effects": [], "caption": "", "actor": 0,
    }


class PageTests(unittest.TestCase):
    def test_consecutive_pages_match_pillow_including_whitespace_pixels(self):
        # The first byte of the payload isn't part of the header.
        a = b"\n #\t\xff\0" * (AREA // 2)
        b = b"\xff\0\x88" * AREA
        stream = io.BytesIO(HEADER + a + HEADER + b)
        for i, pixels in enumerate([a, b], 1):
            page = _Page(stream, i)
            self.assertEqual(page.digest, hashlib.sha256(pixels).digest())
            self.assertIsNone(page.surface)
            expected = Image.frombytes("RGB", (1280, 720), pixels)
            surface = page.background()
            self.assertIs(page.background(), surface)
            self.assertIsNone(page.pixels)
            self.assertEqual(
                bytes(surface.get_data()), expected.convert("RGBA").tobytes("raw", "BGRA")
            )
        self.assertFalse(stream.read())

    def test_only_complete_opaque_movie_pages_are_accepted(self):
        for data in [
            b"", b"P5\n1280 720\n255\n", b"P6\n1280 721\n255\n",
            b"P6\n1280 720\n65535\n", HEADER + b"x" * (3 * AREA - 1),
        ]:
            with self.subTest(size=len(data)), self.assertRaisesRegex(ValueError, "Scene 7"):
                _Page(io.BytesIO(data), 7)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def render(self, pages, stream, mouth, code=0):
        movie = {
            "bpm": 120, "hosts": False, "duo": False, "portraits": {}, "credits": [],
            "cues": [cue(page, i) for i, page in enumerate(pages)],
        }
        backgrounds = []

        def encode(path, background, effects, cue, actor, mouth, motion, *, opaque):
            self.assertEqual(opaque, sys.byteorder == "little")
            backgrounds.append(background)
            path.write_bytes(bytes(background.get_data()[:4]) + mouth.tobytes())

        with (
            patch("render.subprocess.check_output", return_value=b"version"),
            patch("render.subprocess.Popen") as popen,
            patch("render.subprocess.run") as mux,
            patch("render.encode", side_effect=encode),
            redirect_stdout(io.StringIO()),
        ):
            child = popen.return_value.__enter__.return_value
            child.stdout = io.BytesIO(stream)
            child.wait.return_value = child.returncode = code
            elapsed = Mock()
            try:
                export(movie, self.work, self.work / "cache", memoryview(mouth),
                       Path(__file__), elapsed, self.work)
            except Exception:
                mux.assert_not_called()
                raise
            self.assertEqual([args[0] for args, _ in elapsed.call_args_list],
                             ["pages", "video", "mux"])
            child.wait.assert_called_once()
            mux.assert_called_once()
        return backgrounds

    def test_background_is_shared_only_within_its_page_and_built_on_first_miss(self):
        a = HEADER + b"\x01\x03\x06" * AREA
        b = HEADER + b"\x02\x03\x05" * AREA
        pages = [1, 1, 2]
        first, same, other = self.render(pages, a + b, b"abc")
        self.assertIs(first, same)
        self.assertIsNot(first, other)
        with patch.object(_Page, "background", side_effect=AssertionError("cache hit")):
            self.assertEqual(self.render(pages, a + b, b"abc"), [])
        self.assertEqual(len(self.render(pages, a + b, b"adc")), 1)
        self.assertEqual((self.work / "cue-1.mp4").read_bytes(), b"\x06\x03\x01\xffd")
        self.assertEqual((self.work / "cue-2.mp4").read_bytes(), b"\x05\x03\x02\xffc")
        # Identical timing and a different second page must miss.
        self.assertEqual(len(self.render(pages, a + a, b"adc")), 1)
        self.assertEqual((self.work / "cue-2.mp4").read_bytes(), b"\x06\x03\x01\xffc")

    def test_extra_missing_or_failed_pages_prevent_muxing(self):
        a = HEADER + b"\0" * (3 * AREA)
        for pages, stream in [([2], a), ([1], a + a), ([1, 2], a)]:
            with self.subTest(pages=pages), self.assertRaises(ValueError):
                self.render(pages, stream, b"ab")
        with self.assertRaises(subprocess.CalledProcessError):
            self.render([1], a, b"a", code=1)
