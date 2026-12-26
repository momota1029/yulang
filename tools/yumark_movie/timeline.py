"""One frame clock for the edit list, subtitle file and 48 kHz soundtrack."""

import json
import math
import wave
from fractions import Fraction
from pathlib import Path

import numpy as np
import labels
import rhythm
import score
from synth import render_score
from tempo import Tempo
from voices import CREDITS, RATE, decode

FPS = 30
BLOCK = RATE // FPS
# write_audio uses a 32-bit RIFF size and four bytes per stereo sample.
MAX_FRAMES = (2**32 - 1 - 36) // (4 * BLOCK)
PREFIX = "yumark.movie/1 "


def score_length(parts, bpm, page):
    # Until a tempo map's coverage is known, rule out only grids or lengths
    # impossible at *any* allowed tempo. arrange checks the actual peak later.
    beats = Fraction(0)
    for part in parts:
        _, division, _, _, _, count, _ = score.unpack(part, bpm or 1, FPS)
        if count <= 0:
            raise ValueError(f"Scene {page}: empty score")
        beats = max(beats, Fraction(count, division))
    if beats * 60 * FPS // (bpm or 600) > MAX_FRAMES:
        raise ValueError(f"Scene {page}: score too long for WAV output")
    return beats


def parse(stdout):
    """Keep ordinary console output out of the versioned movie stream."""
    bpm = hosts = music = None
    page = 0
    duo, portraits, parts = False, {}, []
    cover = False
    guide = tempo = None
    pending, cues = [], []
    marks, block = [], None

    def finish(cue, beats, text):
        nonlocal pending, parts, tempo, marks
        if not isinstance(beats, (int, Fraction)) or beats <= 0:
            raise ValueError("Every cue needs a positive duration")
        if beats * 60 * FPS // 600 > MAX_FRAMES:
            raise ValueError("Movie too long for WAV output")
        if cover and ["cover"] not in pending:
            pending.insert(0, ["cover"])
        minimum = float(beats) if isinstance(beats, Fraction) else beats
        cue.update(caption=text, minimum=minimum)
        if marks:
            if not parts:
                raise ValueError(f"Scene {page}: marks need a score")
            cue["marks"] = marks
            marks = []
        if tempo is not None:
            if not parts:
                raise ValueError(f"Scene {page}: tempo needs a score")
            cue["tempo"] = tempo
            tempo = None
        if parts:
            cue["parts"] = parts
            if guide is not None:
                cue["guide"] = guide
            parts = []
        cues.append(cue)
        pending = []

    def finish_performance():
        # Only perform can close a cue. Other simultaneous parts also set its length.
        if block is not None:
            raise ValueError(f"Scene {page}: expected end_mark for {block[2]!r}")
        if marks and not parts:
            raise ValueError(f"Scene {page}: marks need a score")
        if tempo is not None and not parts:
            raise ValueError(f"Scene {page}: tempo needs a score")
        if not any(map(score.is_performance, parts)):
            if not marks:
                labels.check_names(pending, {}, page)
            return
        beats = score_length(parts, None if tempo else bpm, page)
        cue = {"page": page, "actor": 0, "effects": pending}
        if beats.denominator == 1:
            beats = beats.numerator
        else:
            cue["score_beats"] = [beats.numerator, beats.denominator]
        finish(cue, beats, "")

    for line in stdout.split("\n"):
        if not line.startswith(PREFIX):
            if line:
                print(line)
            continue
        item = json.loads(line[len(PREFIX) :])
        if bpm is None:
            match item:
                case ["movie", int(n), bool(show)] if 1 <= n <= 600:
                    bpm, hosts = n, show
                    continue
            raise ValueError("Expected write_movie with bpm in 1..600")
        if block is not None:
            if item == ["end_mark"]:
                if not block[4]:
                    raise ValueError(f"Scene {page}: {block[1]} needs a hit effect")
                pending.append(block)
                block = None
            else:
                block[4].append(labels.inner(item, page))
            continue
        match item:
            case ["music", str(path), int(gain), int(delay)] if (
                not page and music is None
            ):
                music = (path, gain, delay)
                continue
            case ["duo"] if not page and not duo and hosts:
                duo = True
                continue
            case ["portrait", actor, str(base), str(talk), str(blink)] if (
                not page
                and hosts
                and actor in CREDITS
                and actor not in portraits
                and base
            ):
                portraits[actor] = [base, talk, blink]
                continue
            case ["duo" | "portrait", *_]:
                raise ValueError(
                    "Use hosts=true and declare each cast member once before scenes"
                )
            case ["scene" | "stage"]:
                finish_performance()
                cover = item[0] == "stage"
                guide = None
                if page and (not cues or cues[-1]["page"] != page):
                    raise ValueError(f"Scene {page} has no dialogue or hold")
                if pending or parts:
                    raise ValueError("Put directions after the scene they apply to")
                page += 1
                continue
        if not page:
            raise ValueError("Use card or scene before the first cue")
        cue = {"page": page, "actor": 0, "effects": pending}
        match item:
            case ["marks", *_]:
                marks.append(labels.packet(item, page))
                continue
            case ["on" | "hits" as mode, name]:
                block = ["linked", mode, labels.name(name, page), [], []]
                continue
            case ["end_mark"]:
                raise ValueError(f"Scene {page}: end_mark needs an on or hits block")
            case ["orb", *_]:
                pending.append(labels.orb(item, page))
                continue
            case ["speak", actor, beats, speed, text, reading] if (
                actor in CREDITS and 50 <= speed <= 200
            ):
                cue.update(actor=actor, speed=speed, reading=reading or text)
            case ["chant", actor, speed, words, text] if (
                actor in CREDITS and 50 <= speed <= 200 and words
            ):
                beats = len(words)
                cue.update(actor=actor, speed=speed, chant=words)
            case ["clip", actor, beats, path, text] if actor in (0, *CREDITS):
                cue.update(actor=actor, clip=path)
            case ["rhythm", int(division), str(raw)]:
                cells = rhythm.pattern(raw, division, 1 if tempo else bpm, FPS)
                cue.update(pattern=cells, division=division)
                beats, text = Fraction(len(cells), division), ""
            case ["listen", beats, gap, sensitivity] if (
                gap > 0 and 0 <= sensitivity <= 100
            ):
                cue["listen"] = [gap, sensitivity]
                text = ""
            case ["tempo", *_]:
                if tempo is not None or parts:
                    raise ValueError(f"Scene {page}: give tempo once before score parts")
                tempo = item
                continue
            case ["play" | "drum" | "score", *_]:
                parts.append(item)
                continue
            case ["guide", list(lanes)] if lanes and guide is None:
                guide = lanes
                continue
            case ["cover"]:
                pending.append(item)
                continue
            case _ if rhythm.direction(item):
                pending.append(item)
                continue
            case ["hold", beats, text]:
                pass
            case ["chapter", str(name)] if name.strip() and not any(
                op[0] == "chapter" for op in pending
            ):
                pending.append(item)
                continue
            case ["sfx", str(_), gain, at] if 0 <= gain <= 200 and at >= 0:
                pending.append(item)
                continue
            case ["fade" | "wipe", n] if n > 0:
                pending.append(item)
                continue
            case ["zoom", n, x, y] if (
                100 <= n <= 800 and 0 <= x <= 640 and 0 <= y <= 360
            ):
                pending.append(item)
                continue
            case ["spot" | "trace", rgb, size, at, *data] if size > 0 and at >= 0:
                if not rhythm.valid_color(rgb):
                    raise ValueError("RGB must use channels in 0..255")
                if item[0] == "trace" and (data[0] < 0 or len(data[1]) < 2):
                    raise ValueError(
                        "trace needs two or more points and nonnegative beats"
                    )
                pending.append(item)
                continue
            case _:
                raise ValueError(
                    f"Scene {page}: invalid direction or argument {str(item)[:110]}"
                )
        finish(cue, beats, text)
    finish_performance()
    if not cues or cues[-1]["page"] != page or pending or parts:
        raise ValueError("Expected a movie ending in a timed cue")
    return {
        "bpm": bpm,
        "hosts": hosts,
        "fps": FPS,
        "music": music,
        "cues": cues,
        "duo": duo,
        "portraits": portraits,
    }


def schedule(movie, folder: Path, voices):
    """Measure takes first. Round absolute beat positions, never a series of durations."""
    bpm = movie["bpm"]
    cursor = elapsed = Fraction(0)
    has_tempo = False
    takes, cast = [], set()

    # At one frame per cell, ties-to-even could map consecutive half-frame
    # positions to the same frame. Keep the old clock for whole-beat scripts.
    subdivided = any(
        "pattern" in cue or "score_beats" in cue or "tempo" in cue
        for cue in movie["cues"]
    )

    def seconds(at):
        return elapsed + (clock.seconds(at) if clock else at * Fraction(60, bpm))

    def frame(beat):
        position = seconds(beat - cursor) * FPS
        return math.floor(position + Fraction(1, 2)) if subdivided else round(position)

    for cue in movie["cues"]:
        clock = None
        peak = bpm
        length = 0
        if "marks" in cue or "tempo" in cue:
            length = score_length(cue["parts"], None, cue["page"])
        if "tempo" in cue:
            has_tempo = True
            clock = Tempo(cue["tempo"], bpm, length, FPS)
            peak = clock.peak
            if "pattern" in cue:
                pattern_end = Fraction(len(cue["pattern"]), cue["division"])
                speed = max(peak, bpm) if pattern_end > clock.end else peak
                rhythm.pattern(cue["pattern"], cue["division"], speed, FPS)
        if "chant" in cue:
            take = chant(cue, voices, frame, cursor)
            cast.add(cue["actor"])
        elif "reading" in cue:
            take = voices.speak(cue["actor"], cue["reading"], cue["speed"])
            cast.add(cue["actor"])
        elif "clip" in cue:
            take = decode(folder / cue["clip"], 1)[:, 0]
        else:
            take = np.empty(0, np.float32)
        takes.append(take)
        start = frame(cursor)
        # Leave at least one frame on either side of a take.
        need = math.ceil(len(take) / BLOCK) + 2 if len(take) else 0
        if "pattern" in cue:
            beats = Fraction(len(cue["pattern"]), cue["division"])
        elif "score_beats" in cue:
            beats = Fraction(*cue["score_beats"])
        elif clock:
            beats = cue["minimum"]
        else:
            beats = max(cue["minimum"], math.floor(need * bpm / (60 * FPS)))
        while frame(cursor + beats) - start < need:
            beats += 1
        end = frame(cursor + beats)
        if end > MAX_FRAMES:
            raise ValueError("Movie too long for WAV output")
        for op in cue["effects"]:
            if op[0] in ("spot", "trace", "sfx") and op[3] >= beats:
                raise ValueError(f"Scene {cue['page']}: {op[0]} starts outside cue")
        offsets = [frame(cursor + i) - start for i in range(math.ceil(beats))] + [
            end - start
        ]
        cue.update(
            start=start,
            end=end,
            beats=float(beats) if isinstance(beats, Fraction) else beats,
            samples=len(take),
            offsets=offsets,
        )
        rhythm.grid_hits(cue, cursor, frame)
        labels.resolve(cue, length, peak, FPS, lambda at: frame(cursor + at) - start, seconds)
        options = {"seconds": seconds} if has_tempo else {}
        if clock:
            options["tempo"] = cue["tempo"]
        score.arrange(cue, cursor, beats, peak, FPS, frame, **options)
        elapsed = seconds(beats)
        cursor += beats
    movie.update(frames=end, credits=[CREDITS[k] for k in CREDITS if k in cast])
    return takes


def chant(cue, voices, frame, cursor):
    # A spoken count is metrically strict. Keep the same one-frame guard as a take.
    start = frame(cursor)
    n = (frame(cursor + cue["minimum"]) - start - 2) * BLOCK
    take = np.zeros(n, np.float32)
    for i, word in enumerate(cue["chant"]):
        data = voices.speak(cue["actor"], word, cue["speed"])
        # The synthesizer's quiet padding has a low noise floor. Preserve
        # 15 ms around the audible region and taper only its outer 5 ms.
        active = np.flatnonzero(abs(data) > 0.005)
        if not len(active):
            raise ValueError(f"Silent chant word: {word}")
        data = data[max(0, active[0] - 720) : active[-1] + 721].copy()
        fade = min(240, len(data) // 2)
        if fade:
            data[:fade] *= np.linspace(0, 1, fade)
            data[-fade:] *= np.linspace(1, 0, fade)
        pos = (frame(cursor + i) - start) * BLOCK
        end = min(n, (frame(cursor + i + 1) - start) * BLOCK)
        if pos + len(data) > end:
            raise ValueError(
                f"Chant word does not fit one beat: {word}. Increase speed or reduce bpm."
            )
        take[pos : pos + len(data)] = data
    return take


def mix(movie, folder, takes, target, score_path=None):
    n = movie["frames"] * BLOCK
    speech = np.zeros(n, np.float32)
    track = np.zeros((n, 2), np.float32)
    if movie["music"]:
        path, gain, delay = movie["music"]
        if not (0 <= gain <= 200 and 0 <= delay <= 60000):
            raise ValueError("Music gain must be 0..200 and delay 0..60000 ms")
        bed = decode(folder / path, 2) * (gain / 100)
        ramp = min(192, len(bed) // 2)
        loops = range(round(delay * RATE / 1000), n, len(bed))
        for i in loops:
            track[i : i + len(bed)] = bed[: n - i]
    rhythm.music_hits(movie, track, RATE, BLOCK)
    if movie["music"]:
        if ramp:
            for i in loops:
                wave_in = track[i : i + ramp]
                wave_in *= np.linspace(0, 1, ramp)[: len(wave_in), None]
                wave_out = track[i + len(bed) - ramp : i + len(bed)]
                wave_out *= np.linspace(1, 0, ramp)[: len(wave_out), None]
        track[-RATE:] *= np.linspace(1, 0, min(n, RATE))[:, None]
    if any("parts" in cue for cue in movie["cues"]):
        bed = render_score(movie, n)
        track += bed
        if score_path is not None:
            write_audio(score_path, bed)
    elif score_path is not None:
        raise ValueError("--score needs play or drum in the manuscript")
    for cue, take in zip(movie["cues"], takes, strict=True):
        start = cue["start"] * BLOCK
        if len(take):
            x = take - take.mean()
            x *= min(
                0.115 / max(np.sqrt((x * x).mean()), 1e-6),
                0.82 / max(abs(x).max(), 1e-6),
            )
            speech[start + BLOCK : start + BLOCK + len(x)] = x
        for op, hits in labels.sounds(cue):
            if op[0] == "hit_sound":
                _, path, gain = op
                fx = decode(folder / path, 2)
                for hit in hits:
                    pos = start + hit["frame"] * BLOCK
                    level = gain / 100 * (1.0 if hit["accent"] else 0.65)
                    track[pos : pos + len(fx)] += fx[: n - pos] * level
            if op[0] == "sfx":
                _, path, gain, at = op
                pos = start + cue["offsets"][at] * BLOCK
                fx = decode(folder / path, 2)
                track[pos : pos + len(fx)] += fx[: n - pos] * (gain / 100)
    track += speech[:, None]
    write_audio(target, track)
    env = np.sqrt(np.mean(speech.reshape(-1, BLOCK) ** 2, axis=1))
    return np.minimum(
        1, np.convolve(np.pad(env, 1), [0.2, 0.6, 0.2], mode="valid") / 0.12
    )


def write_audio(target, track):
    track *= min(1.12, 0.9 / max(abs(track).max(), 0.01))
    with wave.open(str(target), "wb") as f:
        f.setparams((2, 2, RATE, 0, "NONE", ""))
        f.writeframes((track * 32767).astype("<i2").tobytes())


def subtitles(movie):
    def stamp(frame):
        ms = round(frame * 1000 / FPS)
        return f"{ms // 3600000:02}:{ms // 60000 % 60:02}:{ms // 1000 % 60:02},{ms % 1000:03}"

    lines = [cue for cue in movie["cues"] if cue["caption"].strip()]
    return "".join(
        f"{i}\n{stamp(c['start'])} --> {stamp(c['end'])}\n{c['caption']}\n\n"
        for i, c in enumerate(lines, 1)
    )
