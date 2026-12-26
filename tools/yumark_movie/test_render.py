"""Compare the pixels sent to the encoder, without invoking FFmpeg."""

import hashlib
import math
import unittest
from unittest.mock import Mock, patch

import cairocffi as cairo
from motion import Motion
from render import FPS, encode


class RenderTests(unittest.TestCase):
    def setUp(self):
        self.page = cairo.ImageSurface(cairo.FORMAT_ARGB32, 1280, 720)
        c = cairo.Context(self.page)
        c.set_source_rgb(0.1, 0.3, 0.8)
        c.paint()
        c.set_source_rgb(0.93, 0.35, 0.27)
        c.arc(720, 420, 235, 0, math.tau)
        c.fill()

    def frames(self, effects, opaque, motion_type=Motion):
        hits = [{"frame": 0, "accent": True}]
        motion = motion_type(None, effects, hits, FPS)
        cue = {"beats": 1, "offsets": [0, 4]}
        frames = []
        with (
            patch("render.subprocess.Popen") as popen,
            patch.object(
                cairo.ImageSurface,
                "mark_dirty",
                autospec=True,
                side_effect=cairo.ImageSurface.mark_dirty,
            ) as copied,
        ):
            pipe = popen.return_value.__enter__.return_value
            pipe.wait.return_value = 0
            pipe.stdin.write.side_effect = lambda data: frames.append(
                hashlib.sha256(data).digest()
            )
            encode(
                "test.mp4", self.page, effects, cue, Mock(), [0] * 4, motion, opaque=opaque
            )
        return frames, copied.call_count

    def test_cover_keeps_trace_coordinates_and_discards_previous_overlays(self):
        points = [[5000, 5000], [54000, 28000], [54000, 5000]]
        effects = [
            ["cover"],
            ["trace", [240, 235, 210], 5, 0, 1, points],
            ["hop", [80, 200, 80], 10, points],
        ]
        expected, copies = self.frames(effects, False)
        self.assertEqual(copies, 0)
        self.assertEqual(len(set(expected)), 4)
        self.assertEqual(self.frames(effects, True), (expected, 3))

    def test_moving_and_unscaled_pages_are_drawn_directly(self):
        for effect in [["zoom", 110, 320, 180], ["pulse", 106], ["shake", 3], None]:
            with self.subTest(effect=effect):
                effects = [["cover"], effect] if effect else []
                expected, _ = self.frames(effects, False)
                self.assertEqual(self.frames(effects, True), (expected, 0))

    def test_a_different_camera_matrix_bypasses_the_snapshot(self):
        class MovingCamera(Motion):
            def camera(self, c, effects):
                super().camera(c, effects)
                if self.frame == 2:
                    c.translate(24, 17)

        effects = [["cover"]]
        expected, _ = self.frames(effects, False, MovingCamera)
        self.assertNotEqual(expected[0], expected[2])
        self.assertEqual(self.frames(effects, True, MovingCamera), (expected, 2))
