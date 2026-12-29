"""Two articulated speakers drawn in a transparent 260 × 320 pixel box."""

from math import cos, pi, sin, tau

import cairocffi as cairo


def draw(c, actor, seconds, beat, mouth, active):
    """Actor 2 faces right, actor 3 faces left. Seconds and beat are cue-local."""
    pen = actor == 2
    voice = max(0, min(1, mouth)) if active else 0
    pulse = (0.5 + 0.5 * cos(tau * beat)) ** 3
    sway = sin(pi * beat + (0.3 if pen else 1.9))
    bob = (7 if active else 3) * pulse + 3 * voice
    blink = abs((seconds + (0.91 if pen else 1.97)) % 3.53 - 2.54)
    c.save()
    c.new_path()
    c.set_line_cap(cairo.LINE_CAP_ROUND)
    c.set_line_join(cairo.LINE_JOIN_ROUND)
    c.rectangle(0, 0, 260, 320)
    c.clip()
    c.push_group()
    if not pen:
        c.translate(260, 0)
        c.scale(-1, 1)
    c.save()
    c.translate(125, 220)
    _boots(c, pen)
    c.translate(3 * sway, -bob)
    c.rotate(0.026 * sway)
    _arm(c, pen, -1, 0.3 + 0.25 * sway)
    _arm(c, pen, 1, 0.65 + 0.35 * pulse if active else 0.15 + 0.15 * sway)
    _jacket(c, pen)
    c.translate(1, -70 + 2 * sin(seconds * 3))
    c.rotate(0.04 * sin(2 * seconds) + (0.05 * voice if active else -0.03))
    if pen:
        _writer(c)
    else:
        _listener(c, beat)
    _face(c, pen, voice, blink)
    c.restore()
    if active:
        c.save()
        c.translate(215, 62 if pen else 86)
        c.rotate(0.18 * sway)
        r = 14 + 5 * pulse
        _line(c, (-3, 0), (r, -r), 8, RED if pen else GOLD)
        _line(c, (5, 12), (r + 4, 10), 7, RED if pen else GOLD)
        c.restore()
    # A paper edge keeps dark outlines readable over dark pages.
    body = c.pop_group()
    _ink(c, PAPER)
    for x, y in ((0, -3), (0, 3), (-3, 0), (3, 0), (-2, -2), (-2, 2), (2, 2), (2, -2)):
        c.save()
        c.translate(x, y)
        c.mask(body)
        c.restore()
    c.set_source(body)
    c.paint()
    c.restore()


INK = (16, 23, 53)
PAPER = (255, 247, 222)
WHITE = (255, 255, 255)
MINT = (101, 239, 207)
TEAL = (30, 173, 183)
GOLD = (255, 207, 67)
OCHRE = (255, 149, 36)
RED = (255, 98, 69)
BERRY = (205, 56, 66)
PINK = (255, 166, 133)
SLATE = (49, 65, 109)


def _ink(c, color):
    c.set_source_rgb(*(v / 255 for v in color))


def _paint(c, color, width):
    c.close_path()
    _ink(c, color)
    if width:
        c.fill_preserve()
        _ink(c, INK)
        c.set_line_width(width)
        c.stroke()
    else:
        c.fill()


def _oval(c, x, y, rx, ry, color, width=0):
    c.save()
    c.translate(x, y)
    c.scale(rx, ry)
    c.arc(0, 0, 1, 0, tau)
    c.restore()
    _paint(c, color, width)


def _path(c, commands, color, width=0):
    c.move_to(*commands[0])
    for p in commands[1:]:
        if len(p) == 2:
            c.line_to(*p)
        else:
            c.curve_to(*p)
    if color is not None:
        _paint(c, color, width)
    else:
        _ink(c, INK)
        c.set_line_width(width)
        c.stroke()


def _line(c, a, b, width, color=INK):
    c.move_to(*a)
    c.line_to(*b)
    _ink(c, color)
    c.set_line_width(width)
    c.stroke()


def _boots(c, pen):
    for side in (-1, 1):
        x = 27 * side
        _line(c, (x, 29), (x, 72), 36)
        _oval(c, x + 5, 70, 25, 15, GOLD if pen else MINT, 6)
        _line(c, (x - 10, 70), (x - 2, 70), 4, WHITE)


def _arm(c, pen, side, lift):
    shirt = RED if pen else MINT
    c.save()
    c.scale(side, 1)
    c.translate(39, 4)
    c.rotate(1.16 - 0.95 * lift if side > 0 else 1.05 - 0.6 * lift)
    for color, width in ((INK, 42), (shirt, 31)):
        _line(c, (0, 0), (33, 0), width, color)
    c.translate(33, 0)
    c.rotate(-0.1 - 1.08 * lift if side > 0 else 0.28)
    for color, width in ((INK, 40), (shirt, 29)):
        _line(c, (0, 0), (26, 0), width, color)
    c.translate(31, 0)
    if side < 0:
        c.scale(1, -1)
    _path(
        c,
        [
            (-16, -5),
            (-21, -19, -10, -26, -5, -16),
            (12, -21, 22, -8, 18, 6),
            (12, 27, -19, 17, -16, -5),
        ],
        PAPER,
        5,
    )
    c.restore()


def _jacket(c, pen):
    _path(
        c,
        [(-45, -18), (-42, 0), (-49, 45), (-43, 66, 51, 64, 50, 42), (41, -18)],
        RED if pen else MINT,
        6,
    )
    _path(
        c,
        [(-42, 14), (-13, 27, 31, 16, 42, 0), (46, 35), (14, 43, -36, 58, -45, 38)],
        BERRY if pen else TEAL,
    )
    if pen:
        _path(
            c,
            [(-43, -17), (-56, 24, -21, 35, 9, 14), (35, 37, 56, 15, 42, -15)],
            PAPER,
            4,
        )
        _oval(c, 10, 14, 11, 11, GOLD, 4)
        _oval(c, 8, 11, 3, 3, WHITE)
        _oval(c, 10, 41, 4, 4, INK)
    else:
        _path(
            c,
            [(-49, -22), (-73, 12, -21, 31, 8, 13), (49, 29, 59, 1, 43, -17)],
            MINT,
            5,
        )
        for x in (-4, 19):
            _line(c, (x, 18), (x - 2, 36), 4)
            _oval(c, x - 2, 36, 3, 4, GOLD, 3)


def _writer(c):
    _path(
        c,
        [
            (-76, 45),
            (-104, 5, -78, -71, -20, -76),
            (61, -87, 103, -4, 76, 41),
            (65, 67, 52, 78, 23, 68),
            (-13, 75, -71, 81, -88, 46),
        ],
        SLATE,
        6,
    )
    _path(
        c,
        [
            (-57, -20),
            (-29, -12, -8, -27, 2, -34),
            (11, -24, 45, -17, 56, -26),
            (107, 47, 56, 65, 7, 65),
            (-66, 65, -78, 32, -57, -20),
        ],
        PAPER,
        5,
    )
    _oval(c, -70, 14, 14, 19, GOLD, 5)
    _line(c, (-68, 10), (-69, 18), 5)
    # A fountain pen nib with a slit and a circular breather hole.
    _path(
        c,
        [
            (-70, -59),
            (-22, -82, 1, -120, 10, -123),
            (17, -124, 35, -84, 72, -61),
            (61, -34),
            (-58, -29),
        ],
        GOLD,
        6,
    )
    _path(
        c,
        [(-66, -57), (-44, -66), (-23, -45, 24, -39, 65, -54), (55, -33), (-55, -32)],
        OCHRE,
    )
    _line(c, (11, -121), (8, -73), 5)
    _oval(c, 8, -72, 10, 10, INK)
    _oval(c, 8, -72, 4, 4, RED)
    _line(c, (-26, -73), (-12, -85), 5, WHITE)
    _path(
        c,
        [
            (-72, -42),
            (-51, -58, 43, -59, 74, -45),
            (84, -39, 79, -20, 69, -21),
            (27, -33, -28, -33, -69, -18),
            (-79, -16, -84, -34, -72, -42),
        ],
        RED,
        6,
    )
    _line(c, (-63, -35), (-43, -40), 5, PAPER)


def _listener(c, beat):
    for side in (-1, 1):
        c.save()
        c.translate(35 * side, -40)
        c.rotate(side * (0.35 + 0.095 * sin(tau * beat + side)))
        _oval(c, 0, -27, 22, 55, PAPER, 6)
        _oval(c, 2, -34, 9, 33, PINK)
        c.restore()
    _oval(c, 0, 2, 87, 79, MINT, 6)
    _line(c, (-16, -68), (-8, -69), 4, WHITE)
    _oval(c, 7, 4, 80, 65, PAPER, 6)
    _path(
        c,
        [
            (-46, 5),
            (-10, -3, 27, -4, 65, 3),
            (105, 13, 80, 67, 4, 67),
            (-57, 67, -75, 20, -46, 5),
        ],
        PAPER,
    )
    _oval(c, 83, 6, 13, 28, TEAL, 5)
    _oval(c, -68, 7, 27, 36, TEAL, 6)
    _oval(c, -74, 7, 22, 31, MINT, 5)
    for x, h in ((-84, 6), (-75, 14), (-66, 9)):
        _line(c, (x, 7 - h), (x, 7 + h), 4)


def _face(c, pen, voice, blink):
    c.translate(16 if pen else 19, 10)
    for side in (-1, 1):
        x = 28 * side
        _oval(c, x * 1.37, 17, 11, 6, PINK)
        height = -22 - 4 * voice
        if pen:
            _line(c, (x - 5, height - side * 1.6), (x + 5, height + side * 1.6), 4)
        else:
            _path(
                c,
                [
                    (x - 7, height + 1),
                    (x - 4, height - 4, x + 4, height - 4, x + 7, height + 1),
                ],
                None,
                4,
            )
        if blink < 0.055:
            _path(c, [(x - 8, 2), (x - 4, -4, x + 4, -4, x + 8, 2)], None, 4)
        else:
            _oval(c, x, 0, 8, 13, INK)
            _oval(c, x + 2, -5, 3, 3, WHITE)
    if voice > 0.06:
        _oval(c, 0, 18, 8 + 4 * voice, 4 + 10 * voice, INK)
        _oval(c, 0, 19 + 4 * voice, 5 + 3 * voice, 1 + 5 * voice, RED)
    else:
        _path(c, [(-8, 15), (-5, 22, 5, 22, 8, 15)], None, 4)
