"""Alternate two release builds on one manuscript per task. Write JSON Lines."""
import argparse
import hashlib
import importlib.util
import json
import os
import resource
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter_ns, process_time_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def child_ns():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1_000_000_000)


def paired(task, run):
    expected = None
    for sample in range(4):
        order = ["before", "after"]
        if sample % 2:
            order.reverse()
        for position, name in enumerate(order):
            children = child_ns()
            output, ns = run(name)
            ns["child_cpu"] = child_ns() - children
            if expected is None:
                expected = output
            if not output or output != expected:
                raise ValueError(f"{task} {name} sample {sample} changed the output")
            print(json.dumps(dict(
                task=task, sample=sample, position=position, build=name,
                bytes=len(output), sha256=hashlib.sha256(output).hexdigest(), ns=ns,
            )), flush=True)


def document(task, builds, folder):
    source = ROOT / "examples" / f"yumark_{task}" / "main.yu"
    target = folder / "output.pdf"

    def run(name):
        target.unlink(missing_ok=True)
        cmd = [builds[name] / "examples/math_pdf", "--timings", "--flow", source, target]
        start = perf_counter_ns()
        result = subprocess.run(cmd, text=True, stderr=subprocess.PIPE, stdout=subprocess.DEVNULL,
                                timeout=120)
        duration = perf_counter_ns() - start
        if result.returncode:
            raise RuntimeError(result.stderr)
        [report] = [line.removeprefix("timings_ns ") for line in result.stderr.splitlines()
                    if line.startswith("timings_ns ")]
        ns = dict(json.loads(report))
        ns["wall"] = duration
        return target.read_bytes(), ns

    paired(task, run)


def video(previous, assets, folder):
    # Use the same opaque storyboard and timing.json. Skip audio, document
    # compilation, page rasterization, cached segments and final muxing.
    import cairocffi as cairo
    from PIL import Image

    sys.path.insert(0, str(ROOT / "tools/yumark_movie"))
    import render
    spec = importlib.util.spec_from_file_location("previous_render", previous)
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    film = json.loads((assets / "timing.json").read_text())
    [cue] = film["cues"]
    if (film["frames"], film["fps"], cue["actor"], cue["caption"]) != (60, 30, 0, ""):
        raise ValueError("expected the silent curves.yu example")
    effects = cue["effects"]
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
        options = {} if name == "before" else {"opaque": True}
        target.unlink(missing_ok=True)
        motion = module.Motion(None, effects, [], film["fps"])
        cpu = process_time_ns()
        start = perf_counter_ns()
        module.encode(target, background, effects, cue, actor, mouth, motion, **options)
        elapsed = perf_counter_ns() - start
        elapsed_cpu = process_time_ns() - cpu
        return target.read_bytes(), {"wall": elapsed, "render_cpu": elapsed_cpu}

    paired("video", run)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=["paths", "graphics", "video"])
    parser.add_argument("before", type=Path, help="release directory, or old render.py for video")
    parser.add_argument("after", type=Path, help="release directory, or curves.movie for video")
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory() as tmp:
        if args.task == "video":
            video(args.before, args.after, Path(tmp))
        else:
            document(args.task, {"before": args.before, "after": args.after}, Path(tmp))
