"""Set TEX_SYMBOLS to a --math build to compare it with the TeX Live sources."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from ams_symbols import math_faces


class MathFaces(unittest.TestCase):
    def test_missing_optional_faces_leave_their_slots_unused(self):
        with tempfile.TemporaryDirectory() as root:
            directory = Path(root) / "cm"
            faces = dict(math_faces(directory))
            self.assertEqual(faces[directory / "cmex10.pfb"], 0xF1000)
            self.assertTrue(all(base <= 0xF1000 for base in faces.values()))
            optional = directory.parent / "cmextra"
            optional.mkdir()
            for size, base in [(7, 0xF1180), (8, 0xF1100), (9, 0xF1080)]:
                path = optional / f"cmex{size}.pfb"
                path.touch()
                faces[path] = base
                self.assertEqual(dict(math_faces(directory)), faces)
            for folder, family, bases in [
                ("euler", "eufm", (0xF1300, 0xF1500, 0xF1700)),
                ("symbols", "msbm", (0xF1280, 0xF1480, 0xF1680)),
                ("symbols", "msam", (0xF1200, 0xF1400, 0xF1600)),
            ]:
                optional = directory.parent / folder
                optional.mkdir(exist_ok=True)
                for size, base in zip((5, 7, 10), bases):
                    path = optional / f"{family}{size}.pfb"
                    path.touch()
                    faces[path] = base
                    self.assertEqual(dict(math_faces(directory)), faces)
            slots = [base + i for _, base in math_faces(directory) for i in range(128)]
            self.assertEqual(len(slots), len(set(slots)))

    @unittest.skipUnless(os.environ.get("TEX_SYMBOLS"), "requires a --math build and TeX Live")
    def test_math_metrics_and_coordinates(self):
        from fontTools.pens.recordingPen import RecordingPen
        from fontTools.t1Lib import T1Font
        from fontTools.ttLib import TTFont

        def outline(glyph):
            pen = RecordingPen()
            glyph.draw(pen)
            return pen.value

        path = subprocess.check_output(["kpsewhich", "cmex10.pfb"], text=True).strip()
        with TTFont(os.environ["TEX_SYMBOLS"]) as font:
            self.assertGreaterEqual(font["OS/2"].usWinAscent, font["head"].yMax)
            self.assertGreaterEqual(font["OS/2"].usWinDescent, -font["head"].yMin)
            target = font.getGlyphSet()
            cmap = font.getBestCmap()
            for file, base in math_faces(Path(path).parent):
                source = T1Font(str(file))
                glyphs = source.getGlyphSet()
                for i, name in enumerate(source["Encoding"][:128]):
                    with self.subTest(face=file.name, slot=i):
                        expected = [] if name == ".notdef" else outline(glyphs[name])
                        if not expected:
                            self.assertNotIn(base + i, cmap)
                            continue
                        actual = target[cmap[base + i]]
                        self.assertEqual(expected, outline(actual))
                        self.assertEqual(glyphs[name].width, actual.width)


if __name__ == "__main__":
    unittest.main()
