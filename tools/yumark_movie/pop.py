"""One cached glyph mask per distinct word. Coordinates are in page points."""

from math import cos, exp
from pathlib import Path

import cairocffi as cairo
from PIL import Image, ImageDraw, ImageFont

_PEAK = 0.12


class Pop:
    def __init__(
        self, font: Path, words: list[str], color: list[int], size: int, x: int, y: int
    ):
        if not words or len(words) > 4096 or not 1 <= size <= 360:
            raise ValueError("Expected 1–4096 words and a font size of 1–360 points")
        if len(color) != 3 or any(not 0 <= v <= 255 for v in color):
            raise ValueError("Expected three RGB channels in 0–255")
        self.color = tuple(v / 255 for v in color)
        self.x, self.y = x, y
        face = ImageFont.truetype(str(font), 2 * size)
        cache = {}
        budget = 16 * 1024 * 1024
        for word in words:
            if (
                len(word) > 256
                or not word.strip()
                or not word.replace("\u3000", " ").isprintable()
            ):
                raise ValueError(
                    "Expected a single visible word or phrase of up to 256 characters"
                )
            if word not in cache:
                mask = _mask(face, word)
                # Test the actual ink at its largest scale, allowing for the
                # 2 px transparent border and two pixels per page point.
                half_w = (mask.get_width() - 4) * (1 + _PEAK) / 4
                half_h = (mask.get_height() - 4) * (1 + _PEAK) / 4
                if half_w > min(x, 640 - x) or half_h > min(y, 360 - y):
                    raise ValueError(
                        f"Word extends beyond the frame at ({x}, {y}): {word!r}"
                    )
                budget -= mask.get_stride() * mask.get_height()
                if budget < 0:
                    raise ValueError("Combined word masks exceed 16 MiB")
                cache[word] = mask
        self.masks = [cache[w] for w in words]

    def paint(self, c: cairo.Context, index: int, age: float, accent: bool) -> None:
        mask = self.masks[index % len(self.masks)]
        amplitude = _PEAK if accent else _PEAK * 0.55
        age = max(0, age)
        scale = (1 + amplitude * exp(-14 * age) * cos(30 * age)) / 2
        c.save()
        c.translate(self.x, self.y)
        c.scale(scale, scale)
        c.set_source_rgb(*self.color)
        c.mask_surface(mask, -mask.get_width() / 2, -mask.get_height() / 2)
        c.restore()


def _mask(face, word):
    stroke = round(face.size / 90)
    left, top, right, bottom = face.getbbox(word, stroke_width=stroke)
    if right - left > 4096 or bottom - top > 2048:
        raise ValueError(f"Word is too large to rasterize: {word!r}")
    image = Image.new("L", (right - left + 4, bottom - top + 4))
    ImageDraw.Draw(image).text(
        (2 - left, 2 - top), word, 255, face, stroke_width=stroke
    )
    # Advances include the empty half of some Japanese punctuation marks.
    box = image.getbbox()
    if not box:
        raise ValueError(f"Word has no visible glyphs: {word!r}")
    l, t, r, b = box
    image = image.crop((l - 2, t - 2, r + 2, b + 2))
    w, h = image.size
    stride = cairo.ImageSurface.format_stride_for_width(cairo.FORMAT_A8, w)
    data = bytearray(image.tobytes("raw", "L", stride))
    return cairo.ImageSurface.create_for_data(data, cairo.FORMAT_A8, w, h, stride)
