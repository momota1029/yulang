"""Render independent cues. Only the final mux has a global video clock."""

import hashlib
import json
import math
import subprocess
import sys
import tempfile
from bisect import bisect_right
from pathlib import Path

import cairocffi as cairo
from motion import Motion
from performer import Performer
from PIL import Image
from PIL import __version__ as pillow_version
from timeline import FPS

FF = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-nostdin", "-y"]


def video_effects(effects):
    """Skip audio-only directions without changing the cue used for timing and mixing."""
    visible = []
    for op in effects:
        if op[0] == "linked":
            inner = [effect for effect in op[4] if effect[0] != "hit_sound"]
            if inner:
                visible.append([*op[:4], inner])
        elif op[0] not in ("sfx", "hit_sound", "chapter"):
            visible.append(op)
    return visible


def export(movie, work, cache, envelope, font, elapsed, folder):
    subprocess.run(
        ["pdftoppm", "-png", "-r", "144", work / "storyboard.pdf", work / "page"],
        check=True,
    )
    elapsed("pages")
    cache.mkdir(parents=True, exist_ok=True)

    common = hashlib.sha256(subprocess.check_output(["ffmpeg", "-version"]))
    actor = Performer(
        font, movie["hosts"], movie["duo"], movie["portraits"], folder, common
    )
    scripts = [
        "render.py",
        "motion.py",
        "pop.py",
        "performer.py",
        "portraits.py",
        "mascots.py",
    ]
    for file in [*(Path(__file__).with_name(name) for name in scripts), font]:
        common.update(file.read_bytes())
    common.update(
        str(
            (movie["hosts"], movie["bpm"], FPS, pillow_version, cairo.cairo_version())
        ).encode()
    )
    digits = len(str(movie["cues"][-1]["page"]))
    last_page, reused = 0, 0
    parts = []
    for i, cue in enumerate(movie["cues"]):
        if cue["page"] != last_page:
            last_page = cue["page"]
            page = work / f"page-{last_page:0{digits}d}.png"
            image_hash = hashlib.sha256(page.read_bytes()).digest()
            with Image.open(page) as image:
                if image.size != (1280, 720):
                    raise ValueError(f"Scene {last_page} has inconsistent paper size")
                # pdftoppm normally emits opaque RGB. A PNG color key can
                # still introduce alpha, and Cairo's ARGB32 is native-endian.
                opaque = (
                    image.mode == "RGB"
                    and "transparency" not in image.info
                    and sys.byteorder == "little"
                )
                raw = image.convert("RGBA").tobytes("raw", "BGRA")
            background = cairo.ImageSurface.create_for_data(
                bytearray(raw), cairo.FORMAT_ARGB32, 1280, 720
            )
        mouth = envelope[cue["start"] : cue["end"]]
        effects = video_effects(cue["effects"])
        hits = cue.get("hits", [])
        # Position in the movie, audio gain and chapter titles don't affect pixels.
        key = common.copy()
        key.update(image_hash)
        key.update(
            json.dumps(
                [
                    effects,
                    cue["caption"],
                    cue["actor"],
                    cue["offsets"],
                    cue["beats"],
                    hits,
                ]
            ).encode()
        )
        key.update(mouth.tobytes())
        segment = cache / (key.hexdigest() + ".clip")
        # One atomic file per entry. A short write or damaged file is a cache miss.
        saved = segment.read_bytes() if segment.is_file() else b""
        payload = saved[32:]
        if payload and hashlib.sha256(payload).digest() == saved[:32]:
            reused += 1
        else:
            actor.prepare(cue["caption"], cue["actor"])
            with tempfile.TemporaryDirectory(dir=cache) as tmp:
                part = Path(tmp) / "part.mp4"
                motion = Motion(font, effects, hits, FPS)
                encode(
                    part, background, effects, cue, actor, mouth, motion, opaque=opaque
                )
                payload = part.read_bytes()
                part.write_bytes(hashlib.sha256(payload).digest() + payload)
                part.replace(segment)
        # Feed only generated relative names to the concat demuxer.
        name = f"cue-{i}.mp4"
        (work / name).write_bytes(payload)
        parts.append(f"file {name}\nduration {len(mouth) / FPS:.9f}\n")
    print(f"Reused {reused}/{len(parts)} video cues", flush=True)
    elapsed("video")
    chapters = chapter_metadata(movie)
    metadata = []
    if chapters:
        (work / "chapters.txt").write_text(chapters, encoding="utf-8")
        metadata = [
            "-f",
            "ffmetadata",
            "-i",
            work / "chapters.txt",
            "-map_chapters",
            "2",
        ]
    (work / "edit.txt").write_text("".join(parts), encoding="ascii")
    subprocess.run(
        [
            *FF,
            "-f",
            "concat",
            "-i",
            work / "edit.txt",
            "-i",
            work / "mix.wav",
            *metadata,
            "-map",
            "0:v:0",
            "-map",
            "1:a:0",
            "-c:v",
            "copy",
            "-c:a",
            "aac",
            "-b:a",
            "192k",
            "-metadata",
            "comment=" + " / ".join(movie["credits"]),
            "-movflags",
            "+faststart",
            work / "film.mp4",
        ],
        check=True,
    )
    elapsed("mux")


def chapter_metadata(movie):
    marks = [
        (cue["start"], op[1])
        for cue in movie["cues"]
        for op in cue["effects"]
        if op[0] == "chapter"
    ]
    if not marks:
        return ""
    lines = [";FFMETADATA1"]
    for i, (start, name) in enumerate(marks):
        end = marks[i + 1][0] if i + 1 < len(marks) else movie["frames"]
        title = "".join(
            "\\" + c if c in "\\;#=" else c for c in " ".join(name.splitlines())
        )
        lines.extend(
            [
                "[CHAPTER]",
                f"TIMEBASE=1/{FPS}",
                f"START={start}",
                f"END={end}",
                "title=" + title,
            ]
        )
    return "\n".join(lines) + "\n"


def _encoder(command, frames):
    # A single BGRA frame is 3.5 MiB. Reduce writer/reader handoffs on
    # Linux without requiring permission to raise the system pipe limit.
    if frames > 1 and sys.platform.startswith("linux"):
        try:
            return subprocess.Popen(command, stdin=subprocess.PIPE, pipesize=1 << 20)
        except PermissionError:
            pass
    return subprocess.Popen(command, stdin=subprocess.PIPE)


def encode(path, background, effects, cue, actor, mouth, motion, *, opaque=False):
    beats, offsets = cue["beats"], cue["offsets"]
    # With an opaque page and no animated layers, every input frame is
    # identical. Duplicate the converted frame inside FFmpeg so that the
    # encoder still sees each tick at the original frame rate.
    still = (
        opaque
        and len(mouth) > 1
        and type(motion) is Motion  # A custom camera can move even without effects.
        and type(actor) is Performer
        and not actor.hosts
        and actor.mask is None
        and all(op[0] == "cover" for op in effects)
    )
    filters = "scale=out_color_matrix=bt709,format=yuv420p"
    if still:
        filters += f",tpad=stop_mode=clone:stop={len(mouth) - 1}"
    command = [
        *FF,
        "-f",
        "rawvideo",
        "-pix_fmt",
        "bgra",
        "-s",
        "1280x720",
        "-framerate",
        str(FPS),
        "-i",
        "pipe:0",
        "-an",
        "-vf",
        filters,
        "-c:v",
        "libx264",
        "-threads",
        "3",
        "-crf",
        "15",
        "-preset",
        "veryfast",
        "-tune",
        "animation",
        "-bf",
        "0",
        "-colorspace",
        "bt709",
        "-color_primaries",
        "bt709",
        "-color_trc",
        "bt709",
        "-video_track_timescale",
        "30000",
        "-movie_timescale",
        "30000",
        path,
    ]
    surface = cairo.ImageSurface(cairo.FORMAT_ARGB32, 1280, 720)
    fixed_cover = (
        not still
        and opaque
        and len(mouth) > 1
        and any(op[0] == "cover" for op in effects)
        and not any(
            op[0] in ("zoom", "pulse", "shake") for _, op in motion.operations(effects)
        )
    )
    covered = None
    with _encoder(command, 1 if still else len(mouth)) as ff:
        for j, opening in enumerate(mouth):
            progress = j / max(1, len(mouth) - 1)
            motion.seek(j)
            k = bisect_right(offsets, j) - 1
            beat = k + min(1, beats - k) * (j - offsets[k]) / (
                offsets[k + 1] - offsets[k]
            )
            pen_beat = beats if j == len(mouth) - 1 else beat
            c = cairo.Context(surface)
            c.save()
            motion.camera(c, effects)
            for op in effects:
                if op[0] == "zoom":
                    _, percent, x, y = op
                    scale = 1 + (percent / 100 - 1) * ease(progress)
                    c.translate(2 * x * (1 - scale), 2 * y * (1 - scale))
                    c.scale(scale, scale)
            c.set_source_surface(background)
            c.get_source().set_extend(cairo.EXTEND_PAD)
            # An opaque padded page replaces every pixel. Snapshot the
            # resampled page before overlays, preserving the camera for them.
            if covered is not None and c.get_matrix().as_tuple() == covered[0]:
                surface.flush()
                surface.get_data()[:] = covered[1]
                surface.mark_dirty()
            else:
                c.paint()
                if fixed_cover and covered is None:
                    surface.flush()
                    covered = c.get_matrix().as_tuple(), bytes(surface.get_data())
            # Match a 62000 x 34000 Yumark drawing at the page's (10, 8) pt margin.
            c.scale(2, 2)
            c.translate(10, 8)
            c.set_line_cap(cairo.LINE_CAP_ROUND)
            c.set_line_join(cairo.LINE_JOIN_ROUND)
            for stream, op in motion.operations(effects):
                if op[0] in ("trace", "spot") and beat >= op[3]:
                    overlay(c, op, beat, beats, pen_beat)
                if op[0] == "hop":
                    stream.hop(c, op)
                if op[0] == "markers":
                    markers(c, op, j)
            c.restore()
            motion.paint(c)
            for op in effects:
                if op[0] in ("fade", "wipe"):
                    ratio = ease(pen_beat / op[1])
                    if op[0] == "fade":
                        c.set_source_rgba(1, 1, 1, 1 - ratio)
                        c.paint()
                    else:
                        c.set_source_rgb(1, 1, 1)
                        c.rectangle(1280 * ratio, 0, 1280, 720)
                        c.fill()
            actor.paint(c, j / FPS, beat, opening, progress)
            surface.flush()
            ff.stdin.write(surface.get_data())
            if still:
                break
        ff.stdin.close()
        if ff.wait():
            raise RuntimeError("FFmpeg could not encode the video cue")


def markers(c, op, frame):
    _, color, windows = op
    rgb = [v / 255 for v in color]
    for start, stop, tracks, *grid in windows:
        if start <= frame < stop:
            if grid:
                cells = grid[0]
                cell = bisect_right(cells, frame) - 1
                phase = (frame - cells[cell]) / (cells[cell + 1] - cells[cell])
                t = (cell + phase) / (len(cells) - 1)
            else:
                t = (frame - start) / (stop - start)
            for points in tracks:
                index = t * (len(points) - 1)
                i = int(index)
                x, y = (a + (b - a) * (index - i) for a, b in zip(points[i], points[i+1]))
                c.set_source_rgba(*rgb, 0.35)
                c.arc(x / 100, y / 100, 12, 0, math.tau)
                c.fill()
                c.set_source_rgb(1, 1, 0.94)
                c.arc(x / 100, y / 100, 5, 0, math.tau)
                c.fill()


def ease(t):
    t = max(0, min(1, t))
    return t * t * (3 - 2 * t)


def overlay(c, op, beat, beats, pen_beat):
    kind, color, size, at, *data = op
    rgb = [channel / 255 for channel in color]
    c.set_source_rgb(*rgb)
    if kind == "trace":
        duration, points = data
        fraction = min(1, max(0, (pen_beat - at) / (duration or beats - at)))
        index = fraction * (len(points) - 1)
        n = min(int(index), len(points) - 2)
        c.set_line_width(size)
        for i in range(n + 1):
            x, y = points[i]
            c.line_to(x / 100, y / 100)
        x, y = (a + (b - a) * (index - n) for a, b in zip(points[n], points[n + 1]))
        c.line_to(x / 100, y / 100)
        c.stroke()
        size *= 1.65
    else:
        x, y = data[0]
    pulse = math.exp(-5 * (beat % 1))
    c.arc(x / 100, y / 100, size * (1 + 0.23 * pulse), 0, math.tau)
    c.fill()
    c.set_source_rgba(*rgb, 0.23)
    c.arc(x / 100, y / 100, size * (2.1 + 0.5 * pulse), 0, math.tau)
    c.fill()
