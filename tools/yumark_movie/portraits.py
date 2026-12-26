"""Local PNG poses, fitted into the same 260 × 320 box as a drawn speaker."""

import hashlib
import io
import math

import cairocffi as cairo
from PIL import Image


class Portrait:
    def __init__(self, folder, poses, digest):
        self.images = []
        size = None
        for name in poses:
            if not name:
                self.images.append(None)
                digest.update(bytes(32))
                continue
            path = folder / name
            data = path.read_bytes()
            digest.update(hashlib.sha256(data).digest())
            try:
                with Image.open(io.BytesIO(data)) as image:
                    if image.format != "PNG" or image.width * image.height > 16_777_216:
                        raise ValueError(f"Expected a PNG up to 16 megapixels: {path}")
                    if size and image.size != size:
                        raise ValueError(
                            f"Portrait poses must have the same dimensions: {path}"
                        )
                    size = image.size
                source = cairo.ImageSurface.create_from_png(io.BytesIO(data))
            except (
                Image.DecompressionBombError,
                cairo.CairoError,
                OSError,
                MemoryError,
            ) as exc:
                raise ValueError(f"Cannot decode portrait: {path}") from exc
            surface = cairo.ImageSurface(cairo.FORMAT_ARGB32, 260, 320)
            c = cairo.Context(surface)
            scale = min(248 / size[0], 304 / size[1])
            c.translate((260 - size[0] * scale) / 2, 318 - size[1] * scale)
            c.scale(scale, scale)
            c.set_source_surface(source)
            c.get_source().set_filter(cairo.FILTER_BEST)
            c.paint()
            self.images.append(surface)

    def draw(self, c, actor, seconds, beat, mouth, active):
        image, talk, blink = self.images
        if blink and (seconds + actor * 0.61) % 3.6 < 0.11:
            image = blink
        elif talk and active and mouth > 0.18:
            image = talk
        lift = 2 + (9 if active else 2) * (0.5 + 0.5 * math.cos(math.tau * beat)) ** 3
        c.set_source_surface(image, 0, -round(lift))
        c.paint()
