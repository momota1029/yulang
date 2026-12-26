"""Resolve a cue's score on the film's absolute beat clock, before synthesis."""

import math
import re
from fractions import Fraction

import rhythm
from synth import DRUM_SECONDS, PATCHES
from voices import RATE


def arrange(cue, cursor, beats, bpm, fps, frame):
    if "parts" not in cue:
        return
    hits = {}
    notes = cue["notes"] = []
    synced = False

    def sample(at):
        return round((cursor + at) * (RATE * 60) / bpm)

    for part in cue["parts"]:
        match part:
            case ["play", sound, root, edo, steps, division, gain, pan, sync, line]:
                if sound not in PATCHES:
                    raise ValueError(f"Unknown play sound: {sound}")
                if not (0 <= root <= 127 and 1 <= edo <= 1200):
                    raise ValueError("play requires root 0..127 and edo 1..1200")
                cells = line.replace("|", " ").split()
                pitched = True
            case ["drum", sound, division, gain, pan, sync, line]:
                if sound not in DRUM_SECONDS:
                    raise ValueError(f"Unknown drum sound: {sound}")
                cells = rhythm.pattern(line, division, bpm, fps)
                pitched = False
            case _:
                raise ValueError(f"Invalid score part: {part}")
        if not (0 <= gain <= 200 and -100 <= pan <= 100):
            raise ValueError("Score gain must be 0..200 and pan -100..100")
        if division < 1 or division * bpm > fps * 60:
            raise ValueError("Score division must leave at least one frame per cell")
        if not cells or len(cells) > beats * division:
            raise ValueError(
                f"Scene {cue['page']}: empty score or part longer than cue"
            )
        synced |= sync
        i = 0
        while i < len(cells):
            cell = cells[i]
            at = Fraction(i, division)
            i += 1
            if cell == ".":
                continue
            if pitched:
                if not re.fullmatch(r"-?[0-9]+(,-?[0-9]+)*", cell):
                    raise ValueError(
                        f"Invalid play cell {cell!r}. Use 0,4,7 or . or a trailing -"
                    )
                chord = [pitch(int(p), root, edo, steps) for p in cell.split(",")]
                while i < len(cells) and cells[i] == "-":
                    i += 1
            else:
                chord = [None]
            accent = cell == "X"
            if sync:
                pos = frame(cursor + at) - cue["start"]
                hits[pos] = hits.get(pos, False) or accent
            for tone in chord:
                note = {
                    "sound": sound,
                    "gain": gain,
                    "pan": pan,
                    "start": sample(at),
                    "end": sample(Fraction(i, division)),
                }
                if pitched:
                    note["step"], note["hz"] = tone
                else:
                    note["accent"] = accent
                notes.append(note)
    if synced:
        if "pattern" in cue or "listen" in cue:
            raise ValueError("Use only one hit source: sync, rhythm or listen")
        cue["hits"] = [{"frame": f, "accent": hits[f]} for f in sorted(hits)]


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
