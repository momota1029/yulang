"""Alternate two builds, checking each result against the first warm-up."""
import argparse
import hashlib
import importlib.util
import json
import os
import resource
from contextlib import ExitStack
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter_ns, process_time_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "2026-12-26-yumark-render"))
from compare import paired


def paper(task, work, folder):
    """Repeat the PDF comparison with user and kernel CPU time separated."""
    source = HERE.parents[2] / "examples" / f"yumark_{task}" / "main.yu"
    target = folder / "output.pdf"

    def run(name):
        binary = work / f"target-{name}/release/examples/math_pdf"
        target.unlink(missing_ok=True)
        previous = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = perf_counter_ns()
        result = subprocess.run(
            [binary, "--timings", "--flow", source, target],
            text=True, stderr=subprocess.PIPE, stdout=subprocess.DEVNULL,
            timeout=120, check=True,
        )
        elapsed = perf_counter_ns() - start
        current = resource.getrusage(resource.RUSAGE_CHILDREN)
        [report] = [
            line.removeprefix("timings_ns ") for line in result.stderr.splitlines()
            if line.startswith("timings_ns ")
        ]
        ns = dict(json.loads(report))
        ns["wall"] = elapsed
        ns["user"] = round((current.ru_utime - previous.ru_utime) * 1e9)
        ns["system"] = round((current.ru_stime - previous.ru_stime) * 1e9)
        return target.read_bytes(), ns

    paired(task, run)


def stages(work, folder):
    """Compile once per process. Command and glyph dumps are outside the timers."""
    font = Path(os.environ["YUMARK_FONTS"]) / "HaranoAjiMincho-Regular.otf"
    pipes = {}
    with ExitStack() as stack:
        for name in ["before", "after"]:
            pipes[name] = stack.enter_context(subprocess.Popen(
                [work / f"driver-{name}", HERE / "polyline.yu", font,
                 folder / f"{name}.txt", folder / f"{name}.glyphs"],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
            ))

        def run(name):
            pipe = pipes[name]
            print(name, file=pipe.stdin, flush=True)
            tag, draw, shape = pipe.stdout.readline().split()
            if tag != name:
                raise ValueError(tag)
            commands = (folder / f"{name}.txt").read_bytes()
            glyphs = (folder / f"{name}.glyphs").read_bytes()
            return commands + b"\0" + glyphs, {"draw": int(draw), "shape": int(shape)}

        paired("stages", run)
        for pipe in pipes.values():
            pipe.stdin.close()
            if pipe.wait(timeout=10):
                raise RuntimeError("driver failed")


def video(task, work, folder):
    import cairocffi as cairo
    from PIL import Image

    sys.path.insert(0, str(work / "after/tools/yumark_movie"))
    import render
    spec = importlib.util.spec_from_file_location(
        "previous", work / "before/tools/yumark_movie/render.py"
    )
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    assets = work / "before-movie/curves.movie"
    film = json.loads((assets / "timing.json").read_text())
    [cue] = film["cues"]
    if (film["frames"], film["fps"], cue["actor"], cue["caption"]) != (60, 30, 0, ""):
        raise ValueError("expected the silent curves.yu example")
    effects = cue["effects"]
    if [op[0] for op in effects] != ["cover", "trace", "trace"]:
        raise ValueError("expected two animated traces")
    if task == "still":
        effects = effects[:1]
    subprocess.run(["pdftoppm", "-png", "-singlefile", "-r", "144",
                    assets / "storyboard.pdf", folder / "page"], check=True)
    with Image.open(folder / "page.png") as page:
        if (page.size != (1280, 720) or page.mode != "RGB"
                or "transparency" in page.info or sys.byteorder != "little"):
            raise ValueError("expected an opaque RGB page on a little-endian host")
        raw = bytearray(page.convert("RGBA").tobytes("raw", "BGRA"))
    background = cairo.ImageSurface.create_for_data(raw, cairo.FORMAT_ARGB32, 1280, 720)
    actor = render.Performer(None, False, False, {}, folder, hashlib.sha256())
    actor.prepare("", 0)
    mouth = [0.0] * film["frames"]
    target = folder / "cue.mp4"

    def run(name):
        module = old if name == "before" else render
        target.unlink(missing_ok=True)
        motion = module.Motion(None, effects, [], film["fps"])
        cpu = process_time_ns()
        start = perf_counter_ns()
        module.encode(target, background, effects, cue, actor, mouth, motion, opaque=True)
        elapsed = perf_counter_ns() - start
        elapsed_cpu = process_time_ns() - cpu
        return target.read_bytes(), {"wall": elapsed, "render_cpu": elapsed_cpu}

    paired(task, run)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=["stages", "video", "still", "graphics", "paths"])
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory() as tmp:
        if args.task == "stages":
            stages(args.work, Path(tmp))
        elif args.task in ("graphics", "paths"):
            paper(args.task, args.work, Path(tmp))
        else:
            video(args.task, args.work, Path(tmp))
