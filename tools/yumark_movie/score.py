"""Resolve a cue's score on the film's absolute beat clock, before synthesis."""

import math
import re
from fractions import Fraction
from heapq import merge

import rhythm
from synth import DRUM_SECONDS, PITCHED, is_morph, morph_frames, validate_harmonics
from voices import RATE


def is_performance(part):
    match part:
        case ["score", ["perform", *_], _, _]:
            return True
    return False


def _control_origin(control, count, low, high, name):
    if type(control) is int:
        if not low <= control <= high:
            raise ValueError("Score gain must be 0..200 and pan -100..100")
        return 0
    match control:
        case ["curve", origin, duration, list(values)]:
            if type(origin) is not int or not 0 <= origin < count:
                raise ValueError(f"{name} curve must start within the part")
            if type(duration) is not int or duration <= 0:
                raise ValueError(f"{name} curve needs a positive integer beat count")
            if len(values) < 2 or not all(
                type(v) in (int, float) and low <= v <= high for v in values
            ):
                raise ValueError(f"{name} curve needs at least two values in {low}..{high}")
            return origin
        case _:
            raise ValueError(f"Invalid score {name}")


def _knots(origin, duration, segments, end, tempo):
    """Yield relative beat positions. Never expand a long curve past the part."""
    if tempo is None:
        for i in range(segments + 1):
            yield Fraction(i * duration, segments)
        return

    _, division, spans = tempo
    cut = min(Fraction(duration), end - origin)
    boundaries = sorted(
        point
        for start, span, _, _ in spans
        for cell in (start, start + span)
        if 0 < (point := Fraction(cell, division) - origin) < cut
    )
    original = (
        Fraction(i * duration, segments)
        for i in range(math.ceil(cut * segments / duration))
    )
    grid = (Fraction(i, 8) for i in range(1, math.ceil(cut * 8)))
    previous = None
    for point in merge(original, grid, boundaries):
        if point != previous:
            yield point
            previous = point
    yield cut
    if cut < duration:
        yield Fraction(duration)


def curve_points(origin, end, duration, values, tempo, position, *, clip=False):
    """Use the same beat knots for fractional frames and samples, including releases."""
    times, levels = [], []
    segments = len(values) - 1

    def add(beat):
        try:
            pos = float(position(origin + beat))
        except OverflowError as error:
            raise ValueError("Score curve duration is too long") from error
        if not math.isfinite(pos):
            raise ValueError("Score curve duration is too long")
        times.append(pos)
        i, fraction = divmod(min(beat, Fraction(duration)) * segments / duration, 1)
        level = values[i]
        if fraction:
            level += (values[i + 1] - level) * float(fraction)
        levels.append(level)

    for beat in _knots(origin, duration, segments, end, tempo):
        if clip and origin + beat >= end:
            break
        add(beat)
    if clip:
        add(end - origin)
    return [times, levels]


def _schedule_curve(cue, control, division, count, tempo, samples):
    if type(control) is int:
        return control
    _, cell, duration, values = control
    origin = Fraction(cell, division)
    end = Fraction(count, division)
    # Share a single set of knots across every note and release in this part.
    curves = cue.setdefault("curves", [])
    curves.append(curve_points(origin, end, duration, values, tempo, samples))
    return {"curve": len(curves) - 1}


def arrange(cue, cursor, beats, bpm, fps, frame, seconds=None, tempo=None):
    if "parts" not in cue:
        return
    hits = {}
    notes = cue["notes"] = []
    cue.pop("curves", None)
    synced = False
    guides = cue.pop("guide", None)
    voice = 0

    def samples(at):
        if seconds is not None:
            return seconds(at) * RATE
        return (cursor + at) * (RATE * 60) / bpm

    def sample(at):
        return round(samples(at))

    for part in cue["parts"]:
        sound, division, gain, pan, sync, count, events, origin_cell, send = _unpack_with_origin(part, bpm, fps)
        if not 0 < count <= beats * division:
            raise ValueError(f"Scene {cue['page']}: empty score or part longer than cue")
        if guides and is_performance(part):
            if voice >= len(guides):
                raise ValueError("More perform voices than score view lanes")
            def local_frame(cell):
                return frame(cursor + Fraction(cell, division)) - cue["start"]

            cue["effects"].append(markers(guides[voice], count, events, local_frame, tempo is not None))
            voice += 1
        synced |= sync
        if not events:
            continue
        # Even at peak tempo the part must fit the stereo PCM RIFF payload.
        # Check this before generating any subdivisions of the beat grid.
        if tempo is not None and count * 60 * RATE * 4 > (2**32 - 37) * division * bpm:
            raise ValueError("Score too long for WAV output")
        gain = _schedule_curve(cue, gain, division, count, tempo, samples)
        pan = _schedule_curve(cue, pan, division, count, tempo, samples)
        origin = sample(Fraction(origin_cell, division)) if is_morph(sound) else None
        blend = None
        if origin is not None and tempo is not None:
            control = ["curve", origin_cell, sound[1], [0.0, 1.0]]
            blend = _schedule_curve(cue, control, division, count, tempo, samples)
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
            if send:
                note["send"] = send
            if origin is not None:
                note["origin"] = origin
            if blend is not None:
                note["blend"] = blend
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


def markers(lane, count, events, local_frame, varying=False):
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
        window = [local_frame(start), local_frame(stop), tracks]
        if varying and stop > start + 1:
            # A sustained chord and a moving voice cross each grid line together.
            window.append([local_frame(i) for i in range(start, stop + 1)])
        windows.append(window)
    return ["markers", [r, g, b], windows]


def unpack(part, bpm, fps):
    """Keep the cue-length reader independent of the synthesis clock."""
    return _unpack_with_origin(part, bpm, fps)[:7]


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
    send = 0
    match source:
        case ["perform", ["reverb", amount, str() | list() as inner], *args]:
            if type(amount) is not int or not 0 <= amount <= 100:
                raise ValueError("reverb send must be an integer in 0..100")
            if isinstance(inner, list) and inner[:1] == ["reverb"]:
                raise ValueError("Cannot nest reverb sends")
            send = amount
            source = ["perform", inner, *args]
        case ["perform", ["reverb", *_], *_]:
            raise ValueError("reverb needs a send percentage and a sound")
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
    if type(division) is not int:
        raise ValueError(f"Invalid score source: {source}")
    controls = max(
        _control_origin(gain, count, 0, 200, "gain"),
        _control_origin(pan, count, -100, 100, "pan"),
    )
    if division < 1 or division > fps * 60 or division * bpm > fps * 60:
        raise ValueError("Score division must leave at least one frame per cell")
    for event in events:
        match event:
            case [start, stop, bool(), list(chord)] if (
                type(start) is int and type(stop) is int
                and origin_cell <= start < stop <= count and bool(chord) == pitched
            ):
                if controls > start:
                    raise ValueError("Gain and pan curves must start by the first attack")
                for tone in chord:
                    match tone:
                        case [step, hz] if type(step) is int and type(hz) in (int, float):
                            if not 16 <= hz <= 16000:
                                raise ValueError("Note outside 16..16000 Hz")
                        case _:
                            raise ValueError(f"Invalid score pitch: {tone}")
            case _:
                raise ValueError(f"Invalid score event: {event}")
    return sound, division, gain, pan, sync, count, events, origin_cell, send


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
