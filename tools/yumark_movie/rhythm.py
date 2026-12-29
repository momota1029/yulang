"""Turn authored subdivisions and music attacks into cue-local frame numbers."""

from bisect import bisect_left
from fractions import Fraction

from detect import detect

HIT_EFFECTS = {"pulse", "shake", "burst", "ripple", "hop", "pop", "hit_sound"}


def pattern(text, division, bpm, fps):
    cells = "".join(text.split()).replace("|", "")
    if not cells or set(cells) - set("xX."):
        raise ValueError(
            "rhythm needs x, X or . cells, optionally separated by spaces or |"
        )
    if division < 1 or division * bpm > fps * 60:
        raise ValueError(
            "rhythm division must be positive and leave at least one frame per cell"
        )
    return cells


def grid_hits(cue, cursor, frame):
    if "pattern" in cue:
        cue["hits"] = [
            {
                "frame": frame(cursor + Fraction(i, cue["division"])) - cue["start"],
                "accent": cell == "X",
            }
            for i, cell in enumerate(cue["pattern"])
            if cell != "."
        ]
    elif "listen" not in cue and any(op[0] in HIT_EFFECTS for op in cue["effects"]):
        cue["hits"] = [
            {"frame": offset, "accent": False} for offset in cue["offsets"][:-1]
        ]


def music_hits(movie, track, rate, block):
    # Detect across cuts so an ongoing sound cannot retrigger at a page boundary.
    by_settings = {}
    for cue in movie["cues"]:
        if "listen" not in cue:
            continue
        if not movie["music"]:
            raise ValueError("listen needs music in the manuscript or --music FILE.wav")
        gap, sensitivity = cue["listen"]
        key = (gap, sensitivity)
        if key not in by_settings:
            attacks = detect(track, rate, gap_ms=gap, sensitivity=sensitivity)
            by_settings[key] = attacks
        hits = by_settings[key]
        start, end = cue["start"] * block, cue["end"] * block
        # Sample membership precedes quantization. An attack immediately before
        # the cut belongs to the outgoing cue, even if it rounds past its end.
        last = cue["end"] - cue["start"] - 1
        offsets = {
            min(last, (t - start + block // 2) // block)
            for t in hits[bisect_left(hits, start) : bisect_left(hits, end)]
        }
        cue["hits"] = [{"frame": offset, "accent": False} for offset in sorted(offsets)]


def direction(item):
    match item:
        case ["pulse", n]:
            return 100 <= n <= 200
        case ["shake", n]:
            return 0 <= n <= 40
        case ["hit_sound", str(path), gain]:
            return bool(path) and 0 <= gain <= 200
        case ["hop", rgb, radius, points]:
            return valid_color(rgb) and 1 <= radius <= 180 and len(points) > 0
        case [kind, rgb, x, y, size, option] if kind in ("ripple", "burst", "pop"):
            if not valid_color(rgb) or not (0 <= x <= 640 and 0 <= y <= 360):
                return False
            if kind == "pop":
                return 1 <= size <= 360 and all(
                    word.strip() for word in option.split("|")
                )
            if kind == "burst":
                return 1 <= size <= 800 and 2 <= option <= 128
            return 1 <= size <= 800 and 1 <= option <= 180
        case _:
            return False


def valid_color(rgb):
    return len(rgb) == 3 and all(0 <= v <= 255 for v in rgb)
