"""Exercise the 64 slots with concurrent CLIs, two builds and a real editor."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify import Server, execute, files


def storage(primary, other, base):
    cache = base / "store"
    os.environ["XDG_CACHE_HOME"] = str(cache)
    (base / "value.yu").write_text("pub score x = x+1\n")
    paths = [base / f"run{i}.yu" for i in range(128)]
    for i, path in enumerate(paths):
        path.write_text(f"use mod value::*\nsay: score {i}\n")

    def observer(server):
        for path in paths:
            events = server.edit(path, "didOpen", text=path.read_text())
            assert not any(m["params"]["diagnostics"] for m in events), path
            server.edit(path, "didClose")

    def run(build, i):
        result = execute(build, paths[i], cache)
        assert result == (0, f"{i+1}\n".encode(), b""), (paths[i], result)

    with Server(primary / "yulang-lsp") as server, ThreadPoolExecutor(4) as pool:
        editor = pool.submit(observer, server)
        tasks = [pool.submit(run, build, i) for i in range(len(paths))
                 for build in (primary, other, primary)]
        for task in tasks:
            task.result()
        editor.result()

    images = files(cache)
    assert 0 < len(images) <= 64, images
    assert all(size <= 4 * 1024**2 + 32 for _, _, size in images.values())
    print(len(images), "occupied slots after 128 paths and 384 CLI calls")
    # A collision may evict the requested input but cannot supply its output.
    for i in reversed(range(len(paths))):
        run(primary, i)
    for build in (other, primary):
        previous = files(cache)
        run(build, 0)
        assert files(cache) != previous, "expected a different build"
        present = files(cache)
        run(build, 0)
        assert files(cache) == present, "same build replaced its own image"

    # The editor cannot publish a clock value. Changing the file and
    # switching the CLI to the other build with opt-out leave the store alone.
    clock = base / "clock.yu"
    clock.write_text("use mod value::*\nsay ((std::time::clock::now()).epoch_nanos)\n")
    with Server(primary / "yulang-lsp") as server:
        server.edit(clock, "didOpen", text=clock.read_text())
    for _ in range(2):
        code, out, err = execute(primary, clock, cache)
        assert code == 0 and not err and int(out.strip()) > 0, (out, err)
    paths[0].write_text("use mod value::*\nsay: score 42\n")
    result = subprocess.run([other / "cli", "run", paths[0]], capture_output=True,
                            check=True, env=dict(os.environ, YULANG_CACHE="off"), timeout=30)
    assert result.stdout == b"43\n" and not result.stderr
    assert files(cache) == present
    print("collisions, alternate build, opt-out, clock ok")


if __name__ == "__main__":
    if not __debug__ or sys.platform != "linux" or os.environ.get("YULANG_CACHE") == "off":
        raise SystemExit("Use Linux with assertions and the default cache enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    parser.add_argument("other", type=Path, help="other build with the same feature and a distinct ID")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        storage(args.primary, args.other, Path(folder))
