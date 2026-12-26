"""Resolve cue-local section names on the score's absolute beat clock."""

from collections import defaultdict
from fractions import Fraction

import rhythm
import score


def name(value, page):
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"Scene {page}: mark needs a nonblank name")
    return value


def packet(item, page):
    match item:
        case ["marks", division, count, list(entries)] if (
            type(division) is int and division > 0 and type(count) is int and count > 0
        ):
            pass
        case _:
            raise ValueError(f"Scene {page}: marks need positive division and cell count")
    for entry in entries:
        match entry:
            case [label, start, span, list(attacks)] if (
                type(start) is int and type(span) is int
                and 0 <= start < start + span <= count
            ):
                name(label, page)
            case _:
                raise ValueError(f"Scene {page}: mark span must fit the score grid")
        for hit in attacks:
            match hit:
                case [cell, bool()] if type(cell) is int and start <= cell < start + span:
                    pass
                case _:
                    raise ValueError(f"Scene {page}: attack outside mark {label!r}")
    return item


def inner(item, page):
    try:
        if isinstance(item, list) and item and item[0] in rhythm.HIT_EFFECTS and rhythm.direction(item):
            return item
    except (TypeError, AttributeError):
        pass
    raise ValueError(f"Scene {page}: on/hits accepts only hit effects before end_mark")


def orb(item, page):
    match item:
        case ["orb", label, list(color), y, width, radius, pan, size] if (
            len(color) == 3 and all(type(v) is int for v in [*color, y, width, radius])
            and rhythm.valid_color(color)
            and 0 <= y <= 360 and 1 <= width <= 320 and 1 <= radius <= 180
        ):
            name(label, page)
        case _:
            raise ValueError(f"Scene {page}: invalid orb color, height, width or radius")
    for curve, kind, low, high in [(pan, "pan", -100, 100), (size, "size", 0, 200)]:
        match curve:
            case [duration, list(values)] if (
                type(duration) is int and duration > 0 and len(values) >= 2
                and all(type(v) in (int, float) and low <= v <= high for v in values)
            ):
                pass
            case _:
                raise ValueError(
                    f"Scene {page}: orb {kind} needs positive beats and two or more "
                    f"values in {low}..{high}"
                )
    return item


def _hits(mode, sections, local_frame):
    hits = {}
    for start, _, attacks in sections:
        if mode == "on":
            hits[local_frame(start)] = True
        else:
            for beat, accent in attacks:
                frame = local_frame(beat)
                hits[frame] = hits.get(frame, False) or accent
    return [{"frame": f, "accent": hits[f]} for f in sorted(hits)]


def check_names(effects, sections, page):
    for op in effects:
        match op:
            case ["linked", _, label, _, _] | ["orb", str(label), *_]:
                if label not in sections:
                    choices = ", ".join(sorted(sections)) or "(none)"
                    raise ValueError(
                        f"Scene {page}: unknown mark {label!r}. Available marks: {choices}"
                    )


def resolve(cue, length, peak, fps, local_frame, seconds):
    page = cue["page"]
    sections = defaultdict(list)
    for _, division, count, entries in cue.get("marks", ()):
        if division > fps * 60 or division * peak > fps * 60:
            raise ValueError(f"Scene {page}: mark division needs one frame per cell")
        if Fraction(count, division) > length:
            raise ValueError(f"Scene {page}: marks extend beyond the score")
        for label, start, span, hits in entries:
            attacks = [(Fraction(i, division), accent) for i, accent in hits]
            sections[label].append((
                Fraction(start, division), Fraction(start + span, division), attacks
            ))
    check_names(cue["effects"], sections, page)

    def position(at):
        return float(seconds(at) * fps - cue["start"])

    for i, op in enumerate(cue["effects"]):
        match op:
            case ["linked", mode, label, _, _]:
                op[3] = _hits(mode, sections[label], local_frame)
            case ["orb", label, color, y, width, radius, pan, size]:
                windows = []
                tempo = cue.get("tempo")
                for start, stop, _ in sorted(sections[label], key=lambda s: s[0]):
                    windows.append([
                        local_frame(start), local_frame(stop),
                        score.curve_points(start, stop, *pan, tempo, position, clip=True),
                        score.curve_points(start, stop, *size, tempo, position, clip=True),
                    ])
                cue["effects"][i] = ["orb", color, y, width, radius, windows]


def sounds(cue):
    """Yield each sound with its own clock, preserving effect order."""
    for op in cue["effects"]:
        if op[0] == "linked":
            if op[3]:
                for effect in op[4]:
                    if effect[0] == "hit_sound":
                        yield effect, op[3]
        elif op[0] in ("hit_sound", "sfx"):
            yield op, cue.get("hits", ())
