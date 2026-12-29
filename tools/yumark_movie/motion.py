"""Cue-local camera and overlays driven by hit streams and score curves."""

from bisect import bisect_right
from math import cos, exp, pi, sin, tau

import cairocffi as cairo
from pop import Pop


class Motion:
    def __init__(self, font, effects, hits, fps):
        self.fps = fps
        self.frames = [hit["frame"] for hit in hits]
        self.accents = [hit["accent"] for hit in hits]
        self.links = []
        self.layers = []
        for op in effects:
            if op[0] == "linked":
                _, _, _, local_hits, ops = op
                child = Motion(font, ops, local_hits, fps)
                self.links.append(child)
                self.layers.append(child)
            elif op[0] == "pop":
                _, color, x, y, size, text = op
                self.layers.append(Pop(font, text.split("|"), color, size, x, y))
            elif op[0] in ("burst", "ripple", "orb"):
                self.layers.append(op)

    def operations(self, effects):
        """Keep the authored order within each pass, including linked cameras and hops."""
        links = iter(self.links)
        for op in effects:
            if op[0] == "linked":
                child = next(links)
                for inner in op[4]:
                    yield child, inner
            else:
                yield self, op

    def seek(self, frame):
        for child in self.links:
            child.seek(frame)
        self.frame = frame
        self.index = bisect_right(self.frames, frame) - 1
        if self.index >= 0:
            self.age = (frame - self.frames[self.index]) / self.fps
            self.accent = self.accents[self.index]

    def camera(self, c, effects):
        # In pixel space. Keep the actor strip independent of the camera.
        for stream, op in self.operations(effects):
            if op[0] == "cover":
                # A 620 x 340 drawing starts at (10,8) pt. Allow one point
                # of overscan so the white page edge never bleeds in.
                scale = 360 / 338
                c.translate(640 * (1 - scale), 360 - 356 * scale)
                c.scale(scale, scale)
            if stream.index < 0:
                continue
            energy = (1 if stream.accent else 0.65) * exp(-12 * stream.age)
            if op[0] == "pulse":
                scale = 1 + energy * (op[1] / 100 - 1)
                c.translate(640 * (1 - scale), 360 * (1 - scale))
                c.scale(scale, scale)
            if op[0] == "shake":
                theta = stream.index * 2.4 + 51 * stream.age
                strength = 2 * op[1] * energy
                c.translate(strength * cos(theta), strength * sin(theta))

    def hop(self, c, op):
        if self.index < 0:
            return
        _, color, radius, points = op
        # Arrive precisely on the hit. Depart in the final 120 ms before it.
        x, y = points[self.index % len(points)]
        if self.index + 1 < len(self.frames):
            end = self.frames[self.index + 1]
            duration = min(end - self.frames[self.index], 0.12 * self.fps)
            u = max(0, 1 - (end - self.frame) / duration)
            t = u * u * (3 - 2 * u)
            a, b = points[(self.index + 1) % len(points)]
            x, y = x + (a - x) * t, y + (b - y) * t
        radius *= 1 + (0.6 if self.accent else 0.32) * exp(-15 * self.age)
        for size, alpha in [(2.1, 0.20), (1, 1)]:
            c.set_source_rgba(*(v / 255 for v in color), alpha)
            c.arc(x / 100, y / 100, radius * size, 0, tau)
            c.fill()

    def paint(self, c):
        c.save()
        c.scale(2, 2)
        self._paint(c)
        c.restore()

    def _paint(self, c):
        for layer in self.layers:
            if isinstance(layer, Motion):
                layer._paint(c)
                continue
            if isinstance(layer, Pop):
                if self.index >= 0:
                    layer.paint(c, self.index, self.age, self.accent)
                continue
            if layer[0] == "orb":
                _orb(c, layer, self.frame)
                continue
            # Let earlier waves finish even when a new hit arrives.
            for i in range(self.index, -1, -1):
                age = (self.frame - self.frames[i]) / self.fps
                if age >= 0.5:
                    break
                _wave(c, layer, age * 2, self.accents[i], i)


def _sample(knots, frame):
    times, levels = knots
    i = bisect_right(times, frame)
    if not i:
        return levels[0]
    if i == len(times):
        return levels[-1]
    t = (frame - times[i - 1]) / (times[i] - times[i - 1])
    return levels[i - 1] + t * (levels[i] - levels[i - 1])


def _orb(c, op, frame):
    _, color, y, halfwidth, radius, windows = op
    rgb = [v / 255 for v in color]
    for start, stop, pan, size in windows:
        if not start <= frame < stop:
            continue
        r = radius * _sample(size, frame) / 100
        if r <= 0:
            continue
        x = 320 + halfwidth * _sample(pan, frame) / 100
        # One opaque core up to radius r and a translucent halo beyond it.
        glow = cairo.RadialGradient(x, y, 0, x, y, 2 * r)
        glow.add_color_stop_rgb(0, *(0.72 + 0.28 * v for v in rgb))
        glow.add_color_stop_rgb(0.36, *rgb)
        glow.add_color_stop_rgb(0.5, *rgb)
        glow.add_color_stop_rgba(0.51, *rgb, 0.36)
        glow.add_color_stop_rgba(0.72, *rgb, 0.12)
        glow.add_color_stop_rgba(1, *rgb, 0)
        c.set_source(glow)
        c.arc(x, y, 2 * r, 0, tau)
        c.fill()


def _wave(c, op, t, accent, index):
    kind, color, x, y, radius, amount = op
    power = 1 if accent else 0.78
    c.set_source_rgba(*(v / 255 for v in color), power * (1 - t) ** 1.5)
    u = 1 - (1 - t) ** 3
    r = radius * power
    if kind == "ripple":
        c.set_line_width(amount * (1.25 - t))
        c.arc(x, y, r * (0.15 + 0.85 * u), 0, tau)
    else:
        c.set_line_width(1 + 3 * (1 - u))
        c.set_line_cap(cairo.LINE_CAP_ROUND)
        for i in range(amount):
            theta = i * tau / amount + index * pi / amount
            length = r * (1 if i % 2 == 0 else 0.83)
            dx, dy = length * cos(theta), length * sin(theta)
            c.move_to(x + dx * (0.32 + 0.65 * u), y + dy * (0.32 + 0.65 * u))
            c.line_to(x + dx * (0.57 + 0.43 * u), y + dy * (0.57 + 0.43 * u))
    c.stroke()
