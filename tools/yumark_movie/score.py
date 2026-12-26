"""Resolve a cue's score on the film's absolute beat clock, before synthesis."""

import math
import re
from fractions import Fraction

import rhythm
from synth import DRUM_SECONDS, PITCHED, is_morph, morph_frames, validate_harmonics
from voices import RATE


def is_performance(part):
    match part:
        case ["score", ["perform", *_], _, _]:
            return True
    return False


def arrange(cue, cursor, beats, bpm, fps, frame):
    if "parts" not in cue:
        return
    hits = {}
    notes = cue["notes"] = []
    synced = False
    guides = cue.pop("guide", None)
    voice = 0

    def sample(at):
        return round((cursor + at) * (RATE * 60) / bpm)

    for part in cue["parts"]:
        sound, division, gain, pan, sync, count, events, origin_cell = _unpack_with_origin(part, bpm, fps)
        if not 0 < count <= beats * division:
            raise ValueError(f"Scene {cue['page']}: empty score or part longer than cue")
        if guides and is_performance(part):
            if voice >= len(guides):
                raise ValueError("More perform voices than score view lanes")
            def local_frame(cell):
                return frame(cursor + Fraction(cell, division)) - cue["start"]

            cue["effects"].append(markers(guides[voice], count, events, local_frame))
            voice += 1
        origin = sample(Fraction(origin_cell, division)) if is_morph(sound) else None
        synced |= sync
        for start, stop, accent, chord in events:
            at = Fraction(start, division)
            if sync:
                pos = frame(cursor + at) - cue["start"]
                hits[pos] = hits.get(pos, False) or accent
            note = {
                "sound": sound,
                "gain": gain,
                "pan": pan,
                "start": sample(at),
                "end": sample(Fraction(stop, division)),
            }
            if origin is not None:
                note["origin"] = origin
            if chord:
                for step, hz in chord:
                    notes.append({**note, "step": step, "hz": hz})
            else:
                notes.append({**note, "accent": accent})
    if guides and voice and voice != len(guides):
        raise ValueError("Fewer perform voices than score view lanes")
    if synced:
        if "pattern" in cue or "listen" in cue:
            raise ValueError("Use only one hit source: sync, rhythm or listen")
        cue["hits"] = [{"frame": f, "accent": hits[f]} for f in sorted(hits)]


def markers(lane, count, events, local_frame):
    """Schedule paths supplied by Yulang on the same clock as the sounding voice."""
    match lane:
        case [[int(r), int(g), int(b)], cells, list(paths)] if (
            cells == count and len(paths) == len(events) and rhythm.valid_color([r, g, b])
        ):
            pass
        case _:
            raise ValueError("Score view must match the performed voice")
    windows = []
    for item, (start, stop, _, _) in zip(paths, events, strict=True):
        match item:
            case [a, b_end, list(tracks)] if a == start and b_end == stop and tracks:
                for track in tracks:
                    if not isinstance(track, list) or len(track) < 2:
                        raise ValueError("Score marker needs at least two points")
                    for point in track:
                        if not (isinstance(point, list) and len(point) == 2 and all(
                            type(v) in (float, int) and -62000 <= v <= 62000 for v in point
                        )):
                            raise ValueError("Invalid score marker point")
            case _:
                raise ValueError("Score view and perform need the same note boundaries")
        windows.append([local_frame(start), local_frame(stop), tracks])
    return ["markers", [r, g, b], windows]


def unpack(part, bpm, fps):
    """Keep the cue-length reader independent of the synthesis clock."""
    return _unpack_with_origin(part, bpm, fps)[:-1]


def _unpack_with_origin(part, bpm, fps):
    """Check the cell-domain data. The source text is metadata for a compiled score."""
    match part:
        case ["score", list(source), count, list(events)] if type(count) is int:
            pass
        case ["play" | "drum", *_]:
            source = part
            count, events = legacy_score(source, bpm, fps)
        case _:
            raise ValueError(f"Invalid score part: {part}")
    origin_cell = 0
    match source:
        case ["play", str() | list() as sound, _, _, _, division, gain, pan, bool(sync), _]:
            pitched = True
        case ["drum", str(sound), division, gain, pan, bool(sync), _]:
            pitched = False
        case ["perform", str() | list() as sound, division, gain, pan, bool(sync)]:
            pitched = isinstance(sound, list) or sound in PITCHED
        case ["perform", list(sound), division, gain, pan, bool(sync), origin_cell] if is_morph(sound):
            if type(origin_cell) is not int or not 0 <= origin_cell < count:
                raise ValueError("morph origin must be a cell within the part")
            pitched = True
        case _:
            raise ValueError(f"Invalid score source: {source}")
    if is_morph(sound):
        morph_frames(sound, bpm)
    elif isinstance(sound, list):
        validate_harmonics(sound)
    elif sound not in (PITCHED if pitched else DRUM_SECONDS):
        raise ValueError(f"Unknown {source[0]} sound: {sound}")
    if any(type(n) is not int for n in (division, gain, pan)):
        raise ValueError(f"Invalid score source: {source}")
    if not (0 <= gain <= 200 and -100 <= pan <= 100):
        raise ValueError("Score gain must be 0..200 and pan -100..100")
    if division < 1 or division * bpm > fps * 60:
        raise ValueError("Score division must leave at least one frame per cell")
    for event in events:
        match event:
            case [start, stop, bool(), list(chord)] if (
                type(start) is int and type(stop) is int
                and origin_cell <= start < stop <= count and bool(chord) == pitched
            ):
                for tone in chord:
                    match tone:
                        case [step, hz] if type(step) is int and type(hz) in (int, float):
                            if not 16 <= hz <= 16000:
                                raise ValueError("Note outside 16..16000 Hz")
                        case _:
                            raise ValueError(f"Invalid score pitch: {tone}")
            case _:
                raise ValueError(f"Invalid score event: {event}")
    return sound, division, gain, pan, sync, count, events, origin_cell


def legacy_score(part, bpm, fps):
    """Read pre-score yumark.movie/1 streams. New manuscripts use std::mark::score."""
    match part:
        case ["play", _, root, edo, steps, _, _, _, _, line]:
            if not (0 <= root <= 127 and 1 <= edo <= 1200):
                raise ValueError("play requires root 0..127 and edo 1..1200")
            cells = line.replace("|", " ").split()
        case ["drum", _, division, _, _, _, line]:
            cells = rhythm.pattern(line, division, bpm, fps)
            return len(cells), [
                (i, i + 1, c == "X", []) for i, c in enumerate(cells) if c != "."
            ]
        case _:
            raise ValueError(f"Invalid score part: {part}")
    events = []
    i = 0
    while i < len(cells):
        start, cell = i, cells[i]
        i += 1
        if cell == ".":
            continue
        if not re.fullmatch(r"-?[0-9]+(,-?[0-9]+)*", cell):
            raise ValueError(
                f"Invalid play cell {cell!r}. Use 0,4,7 or . or a trailing -"
            )
        chord = [pitch(int(p), root, edo, steps) for p in cell.split(",")]
        while i < len(cells) and cells[i] == "-":
            i += 1
        events.append((start, i, False, chord))
    return len(cells), events


# One fixed set of target ratios relative to the tonic. This is an explicit
# voicing choice, not nearest rounding of 12-EDO pitches or chord recognition.
RATIOS = (
    1,
    16 / 15,
    9 / 8,
    6 / 5,
    5 / 4,
    4 / 3,
    45 / 32,
    3 / 2,
    8 / 5,
    5 / 3,
    9 / 5,
    15 / 8,
)


def pitch(offset, root, edo, steps=False):
    if steps:
        step = offset
    else:
        octave, degree = divmod(offset, 12)
        step = octave * edo + round(edo * math.log2(RATIOS[degree]))
    if abs(step) > 12 * edo:
        raise ValueError("Pitch offset exceeds 12 octaves")
    hz = 440 * 2 ** ((root - 69) / 12 + step / edo)
    if not 16 <= hz <= 16000:
        raise ValueError("Note outside 16..16000 Hz")
    return step, hz
