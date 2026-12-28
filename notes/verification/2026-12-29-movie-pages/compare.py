"""Compare complete silent movie exports from the same prepared storyboards."""
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import resource
import shutil
import sys
import tempfile
import time
from contextlib import redirect_stdout

import numpy as np


def load(name, root):
    spec = importlib.util.spec_from_file_location(name, root / "render.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime + time.process_time()


def trial(root, module, plan, font, target, cache):
    movie = json.loads((plan / "timing.json").read_text())
    assert not movie["hosts"] and not movie["portraits"] and not movie["music"]
    mouth = np.zeros(movie["frames"], dtype=np.float32)
    stages = {}

    def elapsed(stage, duration=None):
        nonlocal last
        now = time.perf_counter() if duration is None else last + duration
        stages[stage] = (now - last) * 1000
        last = now

    log = io.StringIO()
    with tempfile.TemporaryDirectory(dir=root) as tmp, redirect_stdout(log):
        work = Path(tmp)
        for name in ("storyboard.pdf", "mix.wav"):
            shutil.copyfile(plan / name, work / name)
        start_cpu = cpu()
        last = start = time.perf_counter()
        module.export(movie, work, cache, mouth, font, elapsed, plan)
        wall = (time.perf_counter() - start) * 1000
        used = (cpu() - start_cpu) * 1000
        result = (work / "film.mp4").read_bytes()
        if not target.exists():
            target.write_bytes(result)
        assert result and result == target.read_bytes()
        n, total = map(int, log.getvalue().split()[1].split("/"))
        assert total == len(movie["cues"])
        return dict(ms=wall, cpu_ms=used, stages=stages, reused=n, cues=total,
                    bytes=len(result), sha256=hashlib.sha256(result).hexdigest())


def run(before, after, plans, root):
    sys.path.insert(0, str(after))
    modules = {name: load(name, path) for name, path in
               (("before", before), ("after", after))}
    font = Path(os.environ["YUMARK_CAPTION_FONT"])
    root.mkdir()
    for name, samples in (("curves", 3), ("scenes", 7)):
        plan = plans / f"{name}.movie"
        for i in range(samples + 1):
            for side in list(modules)[::(-1 if i % 2 else 1)]:
                # Each curve export is a miss. The longer fixture primes
                # its eight clips once, then reuses the same cache.
                cache = root / f"{side}-{name}-{i if name == 'curves' else 0}"
                row = trial(root, modules[side], plan, font, root / f"{name}.mp4", cache)
                assert row["reused"] == (8 if i and name == "scenes" else 0)
                print(json.dumps(dict(name=name, sample=i, version=side, **row)), flush=True)


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
