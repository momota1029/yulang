"""Caption masks and two speakers, with optional drawn or local PNG poses."""

from math import cos, exp, pi, sin, tau
from pathlib import Path
from unicodedata import combining

import cairocffi as cairo
import mascots
from PIL import Image, ImageDraw, ImageFont
from portraits import Portrait

INK = (0.04, 0.09, 0.29)
BLUE = (0.09, 0.17, 0.71)
PALE = (0.87, 0.91, 0.98)
APRICOT = (1.0, 0.75, 0.60)
MINT = (0.53, 1.0, 0.82)
RED = (1.0, 0.32, 0.19)


class Performer:
    def __init__(self, font: Path, hosts: bool, duo, portraits, folder, digest):
        self.font = font
        self.hosts = hosts
        self.actors = {}
        digest.update(bytes([duo]))
        for actor in (2, 3):
            if actor in portraits:
                digest.update(bytes([actor]))
                self.actors[actor] = Portrait(folder, portraits[actor], digest).draw
            elif duo:
                self.actors[actor] = mascots.draw

    def prepare(self, caption: str, actor: int) -> None:
        self.actor = actor
        self.mask = _caption(self.font, caption) if caption.strip() else None

    def paint(
        self,
        c: cairo.Context,
        seconds: float,
        beat: float,
        mouth: float,
        progress: float,
    ) -> None:
        if not self.hosts and self.mask is None:
            return
        c.save()
        c.new_path()
        c.set_source_rgb(1, 1, 1)
        c.rectangle(0, 566, 1280, 154)
        c.fill()
        for width, color in ((1280, PALE), (1280 * progress, BLUE)):
            c.set_source_rgb(*color)
            c.rectangle(0, 566, width, 3)
            c.fill()
        if self.mask is not None:
            c.set_source_rgb(*INK)
            c.mask_surface(self.mask, 0, 570)
        pulse = exp(-5 * (beat % 1))
        for i in range(4):
            active = int(beat) % 4 == i
            radius = 4 + 2 * pulse if active else 3
            _oval(c, 613 + 18 * i, 700, radius, radius, RED if active else PALE)
        if self.hosts:
            c.set_line_cap(cairo.LINE_CAP_ROUND)
            for actor, x in ((2, 90), (3, 1190)):
                c.save()
                if actor in self.actors:
                    c.translate(24 if actor == 2 else 996, 246)
                    self.actors[actor](
                        c, actor, seconds, beat, mouth, actor == self.actor
                    )
                else:
                    c.translate(x, 649)
                    _host(c, actor, actor == self.actor, seconds, pulse, mouth)
                c.restore()
        c.restore()


def _caption(path, text):
    for size in range(46, 31, -2):
        font = ImageFont.truetype(str(path), size)
        for lines in _wraps(text.strip()):
            boxes = [font.getbbox(s) for s in lines]
            if any(r - l > 968 or b - t > 50 for l, t, r, b in boxes):
                continue
            mask = Image.new("L", (1280, 120))
            draw = ImageDraw.Draw(mask)
            for i, (line, (l, t, r, b)) in enumerate(zip(lines, boxes)):
                y = 65 + (2 * i + 1 - len(lines)) * 27
                draw.text((640 - (l + r) // 2, y - (t + b) // 2), line, 255, font)
            return cairo.ImageSurface.create_for_data(
                bytearray(mask.tobytes()), cairo.FORMAT_A8, *mask.size
            )
    raise ValueError("Caption does not fit two lines. Split it into shorter cues.")


def _wraps(text):
    if len(text) > 256:
        return
    lines = text.splitlines()
    if len(lines) <= 2:
        yield lines
    if len(lines) != 1:
        return

    # Favour punctuation and spaces near the centre. Keep closing marks
    # with the preceding word and combining characters with their base.
    def penalty(i):
        return abs(2 * i - len(text)) + (0 if text[i - 1] in " 。、！？，,.!?" else 8)

    for i in sorted(range(1, len(text)), key=penalty):
        left, right = text[:i].rstrip(), text[i:].lstrip()
        if left[-1] in "「『（【(" or right[0] in "。、」』）】)！？，,.!?ー":
            continue
        if not combining(right[0]):
            yield left, right


def _oval(c, x, y, rx, ry, color):
    c.save()
    c.translate(x, y)
    c.scale(rx, ry)
    c.set_source_rgb(*color)
    c.arc(0, 0, 1, 0, tau)
    c.fill()
    c.restore()


def _host(c, actor, active, t, pulse, mouth):
    side = 1 if actor == 2 else -1
    c.translate(0, -5 * pulse - 6 * mouth if active else 1.6 * sin(t * 3))
    c.rotate(side * (0.08 * sin(3 * t) if active else -0.06))
    if active:
        c.set_source_rgb(*BLUE)
        c.set_line_width(4)
        for angle in (-0.6, 0, 0.6):
            x, y = sin(angle), -cos(angle)
            c.move_to(48 * x, 48 * y)
            c.rel_line_to((6 + 7 * pulse) * x, (6 + 7 * pulse) * y)
        c.stroke()
    if actor == 2:
        c.arc(0, 0, 37, 0, tau)
        color = APRICOT
    else:
        for i, (x, y) in enumerate(((21, -21), (21, 21), (-21, 21), (-21, -21))):
            c.arc(x, y, 14, (i - 1) * pi / 2, i * pi / 2)
        c.close_path()
        color = MINT
    c.set_source_rgb(*(color if active else PALE))
    c.fill_preserve()
    c.set_source_rgb(*INK)
    c.set_line_width(3.5)
    c.stroke()
    c.translate(4 * side, -2)
    blink = (t + actor * 0.61) % (3.1 + actor * 0.23) < 0.115
    for x in (-13, 13):
        _oval(c, x, -5, 4, 1.5 if blink else 5.5, INK)
        _oval(c, x * 1.5, 6, 5, 2, RED if active else (0.64, 0.75, 0.94))
    if active and mouth > 0.08:
        _oval(c, 0, 12, 5 + 3 * mouth, 2.5 + 8 * mouth, INK)
        if mouth > 0.48:
            _oval(c, 0, 12 + 4.5 * mouth, 3.5, 3 * mouth, APRICOT)
    else:
        c.set_line_width(2.8)
        c.move_to(-6, 10)
        c.curve_to(-3, 15, 3, 15, 6, 10)
        c.stroke()
