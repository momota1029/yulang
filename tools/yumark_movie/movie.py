"""Build a talking video from one execution of a trusted Yumark manuscript."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter

SIDECARS = ("storyboard.pdf", "timing.json", "mix.wav", "subtitles.srt")


def check_outputs(source, dest, folder, movie, sidecars=SIDECARS):
    inputs = {source}
    for images in movie["portraits"].values():
        inputs.update(source.parent / name for name in images if name)
    if movie["music"]:
        inputs.add(source.parent / movie["music"][0])
    for cue in movie["cues"]:
        if "clip" in cue:
            inputs.add(source.parent / cue["clip"])
        inputs.update(
            source.parent / op[1]
            for effect in cue["effects"]
            for op in (effect[4] if effect[0] == "linked" else [effect])
            if op[0] in ("sfx", "hit_sound")
        )
    inputs = {path.resolve() for path in inputs}
    for path in [dest, *(folder / name for name in sidecars)]:
        if path.resolve() in inputs or path.is_dir():
            raise ValueError(f"Output would replace an input or directory: {path}")


def main():
    cli = argparse.ArgumentParser(prog="yuami movie", description=__doc__)
    cli.add_argument("source", type=Path, help="Yumark .yu file using std::mark::movie")
    cli.add_argument(
        "-o", "--output", type=Path, help="output .mp4 (default: beside the source)"
    )
    cli.add_argument(
        "--plan",
        action="store_true",
        help="only write storyboard, timings, subtitles and audio",
    )
    cli.add_argument(
        "--music",
        type=Path,
        help="local PCM WAV backing track, overrides the manuscript path",
    )
    cli.add_argument(
        "--score",
        action="store_true",
        help="also write score.wav with only the instrumental parts",
    )
    cli.add_argument("--delay", type=int, help="music start delay in milliseconds")
    cli.add_argument(
        "--voicevox",
        type=Path,
        help="local VOICEVOX directory (default: $YUMARK_MOVIE_HOME/.voicevox)",
    )
    cli.add_argument(
        "--cache", type=Path, help="directory for reusable takes and video segments"
    )
    cli.add_argument(
        "--timings", action="store_true", help="print elapsed seconds per stage"
    )
    yulang = sys.argv[1]
    args = cli.parse_args(sys.argv[2:])
    source = args.source.resolve()
    dest = (args.output or source.with_suffix(".mp4")).absolute()
    if (
        dest.suffix.lower() != ".mp4"
        or dest.resolve() == source
        or not source.is_file()
    ):
        cli.error("expected a readable manuscript and a separate .mp4 output path")
    home = os.environ.get("YUMARK_MOVIE_HOME")
    models = args.voicevox or (Path(home) / ".voicevox" if home else None)
    folder = dest.with_suffix(".movie")
    cache = args.cache or folder / "cache"
    previous = perf_counter()

    def elapsed(name, duration=None):
        nonlocal previous
        if args.timings:
            # Streaming overlaps page generation with video encoding.
            # Count only the time spent waiting for the requested pages.
            now = perf_counter() if duration is None else previous + duration
            print(f"{name} {now - previous:.3f}s", flush=True)
            previous = now

    from timeline import mix, parse, schedule, subtitles
    from voices import Voices

    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp)
        pdf = work / "storyboard.pdf"
        result = subprocess.run(
            [yulang, "run", "-o", pdf, source],
            check=True,
            stdout=subprocess.PIPE,
            encoding="utf-8",
        )
        movie = parse(result.stdout)
        info = subprocess.check_output(
            ["pdfinfo", pdf], text=True, env={**os.environ, "LC_ALL": "C"}
        )
        count = re.search(r"^Pages:\s+(\d+)", info, re.MULTILINE)
        if not count or int(count[1]) != movie["cues"][-1]["page"]:
            raise ValueError(
                "Expected exactly one PDF page per scene. Check for overflowing content."
            )
        if not re.search(r"^Page size:\s+640 x 360 pts", info, re.MULTILINE):
            raise ValueError("Expected a 640 x 360 pt movie page")
        elapsed("manuscript")
        if args.music:
            _, gain, delay = movie["music"] or (None, 40, 0)
            movie["music"] = [str(args.music.resolve()), gain, delay]
        if args.delay is not None:
            if not movie["music"]:
                raise ValueError("--delay needs music")
            movie["music"] = [*movie["music"][:2], args.delay]
        sidecars = SIDECARS + (("score.wav",) if args.score else ())
        check_outputs(source, dest, folder, movie, sidecars)
        takes = schedule(movie, source.parent, Voices(cache / "voice", models))
        elapsed("voices")
        envelope = mix(
            movie,
            source.parent,
            takes,
            work / "mix.wav",
            work / "score.wav" if args.score else None,
        )
        # Keep the original part declarations. Resolved pitches are already in notes.
        for cue in movie["cues"]:
            if "parts" in cue:
                cue["parts"] = [
                    part[1] if part[0] == "score" else part for part in cue["parts"]
                ]
        (work / "timing.json").write_text(
            json.dumps(movie, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
        (work / "subtitles.srt").write_text(subtitles(movie), encoding="utf-8")
        elapsed("mix")
        print(
            f"{count[1]} pages, {len(takes)} cues, {movie['frames']} frames, "
            f"{movie['frames'] / movie['fps']:.3f}s",
            flush=True,
        )
        if movie["credits"]:
            print(" / ".join(movie["credits"]), flush=True)
        if not args.plan:
            from render import export

            font = Path(
                os.environ.get("YUMARK_CAPTION_FONT", "HaranoAjiGothic-Medium.otf")
            )
            export(movie, work, cache / "video", envelope, font, elapsed, source.parent)
        folder.mkdir(parents=True, exist_ok=True)
        for name in sidecars:
            (work / name).replace(folder / name)
        if not args.plan:
            (work / "film.mp4").replace(dest)
        print(folder if args.plan else dest)


if __name__ == "__main__":
    try:
        main()
    except ImportError as exc:
        sys.exit(
            f"yuami movie: {exc}. Install the movie dependencies and set YUMARK_MOVIE_PYTHON."
        )
    except (ValueError, RuntimeError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"yuami movie: {exc}")
