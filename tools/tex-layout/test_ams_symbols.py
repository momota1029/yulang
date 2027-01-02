"""Set TEX_SYMBOLS to a --math build to compare it with the TeX Live sources."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from ams_symbols import math_faces


class MathFaces(unittest.TestCase):
    def test_missing_cmextra_faces_leave_their_slots_unused(self):
        with tempfile.TemporaryDirectory() as root:
            directory = Path(root) / "cm"
            faces = dict(math_faces(directory))
            self.assertEqual(faces[directory / "cmex10.pfb"], 0xF1000)
            optional = directory.parent / "cmextra"
            optional.mkdir()
            for size, base in [(7, 0xF1180), (8, 0xF1100), (9, 0xF1080)]:
                path = optional / f"cmex{size}.pfb"
                path.touch()
                faces[path] = base
                self.assertEqual(dict(math_faces(directory)), faces)
            slots = [base + i for _, base in math_faces(directory) for i in range(128)]
            self.assertEqual(len(slots), len(set(slots)))

    @unittest.skipUnless(os.environ.get("TEX_SYMBOLS"), "requires a --math build and TeX Live")
    def test_extension_metrics_and_coordinates(self):
        from fontTools.pens.recordingPen import RecordingPen
        from fontTools.t1Lib import T1Font
        from fontTools.ttLib import TTFont

        def outline(glyph):
            pen = RecordingPen()
            glyph.draw(pen)
            return pen.value

        path = subprocess.check_output(["kpsewhich", "cmex10.pfb"], text=True).strip()
        with TTFont(os.environ["TEX_SYMBOLS"]) as font:
            self.assertGreaterEqual(font["OS/2"].usWinDescent, -font["head"].yMin)
            target = font.getGlyphSet()
            cmap = font.getBestCmap()
            for file, base in math_faces(Path(path).parent):
                if base < 0xF1000:
                    continue
                source = T1Font(str(file))
                glyphs = source.getGlyphSet()
                for i, name in enumerate(source["Encoding"][:128]):
                    with self.subTest(face=file.name, slot=i):
                        glyph = glyphs[name]
                        actual = target[cmap[base + i]]
                        self.assertEqual(outline(glyph), outline(actual))
                        self.assertEqual(glyph.width, actual.width)


if __name__ == "__main__":
    unittest.main()
