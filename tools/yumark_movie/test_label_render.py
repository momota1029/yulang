"""Independent hit streams and score automation, without FFmpeg or a font."""

import copy
import struct
import unittest
from unittest.mock import patch

import cairocffi as cairo
import test_render
from motion import Motion
from render import FPS, video_effects


def linked(name, frame, *ops):
    return ["linked", "on", name, [{"frame": frame, "accent": True}], list(ops)]


def picture(ops, frame):
    surface = cairo.ImageSurface(cairo.FORMAT_ARGB32, 1280, 720)
    motion = Motion(None, ops, [], FPS)
    motion.seek(frame)
    motion.paint(cairo.Context(surface))
    surface.flush()

    def pixel(x, y):
        offset = y * surface.get_stride() + 4 * x
        return struct.unpack_from("=I", surface.get_data(), offset)[0]

    return pixel


class LabelRenderTests(unittest.TestCase):
    def test_linked_camera_and_hop_start_on_their_own_hits(self):
        # The encoder fixture also has an unrelated hit on frame zero.
        encoder = test_render.RenderTests()
        encoder.setUp()
        cover = [["cover"]]
        still, _ = encoder.frames(cover, False)
        for op, copies in (
            (["pulse", 115], 0),
            (["shake", 8], 0),
            (["hop", [240, 100, 120], 12, [[16000, 10000]]], 3),
        ):
            with self.subTest(op=op):
                immediate, _ = encoder.frames([*cover, op], False)
                delayed = [*cover, linked("bass", 2, op)]
                expected = still[:2] + immediate[:2]
                self.assertNotEqual(still, expected)
                self.assertEqual(encoder.frames(delayed, True), (expected, copies))

    def test_pop_indexes_are_local_even_with_overlapping_waves(self):
        calls = []

        class FakePop:
            def __init__(self, font, words, *args):
                self.word = words[0]

            def paint(self, c, index, age, accent):
                calls.append((self.word, index, age, accent))

        def word(name):
            return ["pop", [255, 255, 255], 320, 180, 16, name]

        burst = ["burst", [255, 20, 20], 320, 180, 60, 8]
        ops = [linked("a", 2, word("a"), burst), word("b"), linked("c", 3, word("c"))]
        ops[0][3].append({"frame": 3, "accent": False})
        ops[2][1] = "hits"
        with patch("motion.Pop", FakePop):
            motion = Motion(None, ops, [{"frame": 1, "accent": True}], FPS)
            motion.seek(3)
            surface = cairo.ImageSurface(cairo.FORMAT_ARGB32, 1280, 720)
            motion.paint(cairo.Context(surface))
        self.assertEqual(
            calls, [("a", 1, 0, False), ("b", 0, 2 / FPS, True), ("c", 0, 0, True)]
        )
        self.assertTrue(any(bytes(surface.get_data())))

    def test_cache_ignores_audio_and_preserves_the_timing_data(self):
        sound = ["hit_sound", "click.wav", 80]
        ripple = ["ripple", [255, 0, 0], 100, 100, 20, 2]
        effects = [sound, linked("a", 2, sound, ripple), linked("b", 3, sound)]
        saved = copy.deepcopy(effects)
        self.assertEqual(video_effects(effects), [linked("a", 2, ripple)])
        self.assertEqual(effects, saved)

    def test_orb_samples_fractional_curves_and_clamps_to_their_ends(self):
        pan = [[1.25, 4.75], [-100, 100]]
        size = [[1.25, 4.75], [0, 200]]
        ops = [["orb", [0, 0, 255], 140, 100, 20, [[1, 6, pan, size]]]]
        self.assertEqual(picture(ops, 1)(440, 280), 0)  # Muted.
        middle = picture(ops, 3)
        self.assertGreater((middle(640, 280) >> 8) & 255, 150)  # Bright core.
        self.assertEqual(middle(672, 280), 0xFF0000FF)
        self.assertTrue(0 < middle(690, 280) >> 24 < 255)  # Fading halo.
        self.assertEqual(middle(730, 280), 0)
        self.assertEqual(picture(ops, 5)(910, 280), 0xFF0000FF)
        self.assertEqual(picture(ops, 6)(840, 280), 0)

    def test_orb_and_linked_ripple_follow_authored_layer_order_without_global_hits(self):
        blue = ["orb", [0, 0, 255], 140, 100, 20, [[1, 3, [[0], [0]], [[0], [100]]]]]
        red = linked("bell", 1, ["ripple", [255, 0, 0], 320, 140, 100, 4])
        self.assertEqual(picture([red, blue], 0)(670, 280), 0)
        self.assertEqual(picture([red, blue], 1)(670, 280), 0xFF0000FF)
        self.assertEqual(picture([blue, red], 1)(670, 280), 0xFFFF0000)
