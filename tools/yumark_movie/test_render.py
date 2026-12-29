"""Compare the pixels sent to the encoder, without invoking FFmpeg."""

import hashlib
import math
import subprocess
import unittest
from unittest.mock import Mock, call, patch

import cairocffi as cairo
from motion import Motion
from render import FPS, Performer, _encoder, encode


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

    def test_pipe_size_is_optional_for_streaming(self):
        command = ["ffmpeg"]
        normal = call(command, stdin=subprocess.PIPE)
        large = call(command, stdin=subprocess.PIPE, pipesize=1 << 20)
        for platform, frames, calls in [
            ("linux", 4, [large, normal]),
            ("linux", 1, [normal]),
            ("darwin", 4, [normal]),
        ]:
            with (
                self.subTest(platform=platform, frames=frames),
                patch("render.sys.platform", platform),
                patch("render.subprocess.Popen") as popen,
            ):
                pipe = Mock()
                popen.side_effect = [PermissionError(), pipe] if len(calls) > 1 else [pipe]
                self.assertIs(_encoder(command, frames), pipe)
                self.assertEqual(popen.call_args_list, calls)

    def test_only_still_opaque_cues_repeat_the_converted_frame(self):
        point = [5000, 7000]
        trace = ["trace", [255, 0, 0], 2, 0, 1, [point, [6000, 7000]]]
        for effects, opaque, hosts, caption, count, still in [
            ([], True, False, "", 12, True),
            ([["cover"]], True, False, " ", 2, True),
            ([["cover"]], True, False, "", 1, False),
            ([], False, False, "", 3, False),
            ([], True, True, "", 3, False),
            ([], True, False, "caption", 3, False),
            ([["fade", 1]], True, False, "", 3, False),
            ([["spot", [255, 0, 0], 2, 0, point]], True, False, "", 3, False),
            ([["cover"], trace], True, False, "", 3, False),
        ]:
            with (
                self.subTest(effects=effects, hosts=hosts, caption=caption, count=count),
                patch("render.subprocess.Popen") as popen,
            ):
                actor = Performer(None, hosts, False, {}, None, hashlib.sha256())
                mask = cairo.ImageSurface(cairo.FORMAT_A8, 8, 8)
                with patch("performer._caption", return_value=mask):
                    actor.prepare(caption, 0)
                pipe = popen.return_value.__enter__.return_value
                pipe.wait.return_value = 0
                encode(
                    "test.mp4",
                    self.page,
                    effects,
                    {"beats": 1, "offsets": [0, count]},
                    actor,
                    [0] * count,
                    Motion(None, effects, [], FPS),
                    opaque=opaque,
                )
                cmd = popen.call_args.args[0]
                filters = cmd[cmd.index("-vf") + 1]
                self.assertEqual(pipe.stdin.write.call_count, 1 if still else count)
                if still:
                    repeat = f",tpad=stop_mode=clone:stop={count - 1}"
                    self.assertTrue(filters.endswith(repeat))
                else:
                    self.assertNotIn("tpad", filters)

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
