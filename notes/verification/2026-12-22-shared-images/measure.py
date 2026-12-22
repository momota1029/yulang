"""Linux, from the repository root. One checked input per temporary store."""
import argparse
from collections import defaultdict
from contextlib import contextmanager
import os
from pathlib import Path
import resource
import shutil
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-22-inference-costs"))
from lsp import Server, alternative


def files(root):
    return {p: (p.stat().st_ino, p.stat().st_mtime_ns, p.stat().st_size)
            for p in root.rglob("*.yuc")}


def summarize(columns):
    for name, rows in columns.items():
        print(f"{name:18}", *(f"{statistics.median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]"
                                for xs in zip(*rows)), flush=True)


@contextmanager
def fixture(source):
    with TemporaryDirectory() as temp:
        root = Path(temp)
        path = root / source.name
        shutil.copyfile(source, path)
        for sibling in ("score160.yu", "series.yu", "late.yu"):
            if (source.parent / sibling).is_file():
                shutil.copyfile(source.parent / sibling, root / sibling)
        yield root, path


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_stime + usage.ru_utime) * 1000


def runs(before, after, root, path, n, cold=False):
    columns = defaultdict(list)
    expectation = None
    count = 0

    def run(build, mode, store, i):
        nonlocal count, expectation
        env = dict(os.environ, XDG_CACHE_HOME=str(store))
        if mode == "off":
            env["YULANG_CACHE"] = "off"
        cpu = child_cpu()
        start = time.perf_counter_ns()
        result = subprocess.run([build / "cli", "run", path.name], env=env, cwd=root,
                                capture_output=True, check=True, timeout=30)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        used = child_cpu() - cpu
        count += 1
        if expectation is None:
            expectation = (result.stdout, result.stderr)
        assert (result.stdout, result.stderr) == expectation, mode
        if i >= 0:
            columns[mode].append((elapsed, used))

    if cold:
        # Balance the three possible positions of each process within
        # a round. Compare both end-to-end cost and the cost of enabling
        # the store on the same binary.
        from itertools import permutations
        orders = list(permutations(("before", "first", "off")))
        for i in range(-1, n):
            for mode in orders[i % len(orders)]:
                run(before if mode == "before" else after, mode, root / f"{mode}-{i}", i)
            assert len(files(root / f"first-{i}")) == 1 and not files(root / f"off-{i}")
        print(path.name, "wall / CPU ms", count, "CLI processes")
        summarize(columns)
        for base in ("before", "off"):
            ratios = [x[0]/y[0] for x, y in zip(columns["first"], columns[base])]
            print("first /", base, f"median pair {statistics.median(ratios):.3f}")
        return

    # The directory for the first invocation of each build has never
    # existed. The two warm stores have distinct, known producers.
    cli = root / "from-cli"
    ls = root / "from-ls"
    run(before, "before", root / "old", -1)
    run(after, "first", cli, -1)
    os.environ["XDG_CACHE_HOME"] = str(ls)
    with Server(after / "yulang-lsp") as server:
        notes = server.edit(path, "didOpen", text=path.read_text())
        assert not any(m["params"]["diagnostics"] for m in notes), notes
    initial = files(cli), files(ls)
    assert all(len(f) == 1 for f in initial), initial
    print("input", path.name, "bytes CLI / LS", *(next(iter(f.values()))[2] for f in initial))
    for i in range(-1, n):
        modes = [(before, "before", root / "old"),
                 (after, "first", root / f"first-{i}"),
                 (after, "warm CLI", cli),
                 (after, "warm LS", ls)]
        if i % 2:
            modes.reverse()
        for build, mode, store in modes:
            run(build, mode, store, i)
            if mode == "first":
                assert len(files(store)) == 1
        assert initial == (files(cli), files(ls)), "warm run replaced an image"
    print("wall / CPU ms", count, "CLI processes, 1 LS")
    summarize(columns)
    wall = {k: statistics.median(r[0] for r in v) for k, v in columns.items()}
    for name in ("warm CLI", "warm LS"):
        print(name, "speedup vs before / first",
              *(f"{wall[k] / wall[name]:.2f}" for k in ("before", "first")))


def edits(before, after, root, path, n):
    original = path.read_text()
    changed = alternative(original)
    store = root / "from-ls"
    os.environ["XDG_CACHE_HOME"] = str(store)
    columns = defaultdict(list)
    with Server(before / "yulang-lsp") as a, Server(after / "yulang-lsp") as b:
        def pair(i, mode, version, text=None):
            notes = []
            for server in ((a, b) if i % 2 == 0 else (b, a)):
                cpu = server.cpu_ns()
                start = time.perf_counter_ns()
                notes.append(server.edit(path, mode, version, text))
                elapsed = (time.perf_counter_ns() - start) / 1e6
                used = (server.cpu_ns() - cpu) / 1e6
                if i >= 0:
                    label = "before" if server is a else "after"
                    columns[f"{label} {mode}"].append((elapsed, used, server.rss_mib()))
            assert notes[0] == notes[1], (mode, notes)
            assert not any(m["params"]["diagnostics"] for m in notes[0]), notes
        for i in range(-1, n):
            if store.exists():
                shutil.rmtree(store)
            pair(i, "didOpen", 1, original)
            assert len(files(store)) == 1
            if i < n - 1:
                pair(-1, "didClose", 1)
        for i in range(-1, n):
            text = original if i % 2 == 0 else changed
            saved = files(store)
            pair(i, "didChange", i + 3, text)
            assert files(store) == saved
            path.write_text(text)
            pair(i, "didSave", i + 3)
            assert files(store) != saved
        pair(-1, "didClose", 1)
    print("input", path.name, "wall / CPU ms / RSS MiB, 2 LS")
    summarize(columns)


def openings(before, after, root, path, n):
    # Compare the first edit in four independent editor processes. Only
    # the server labelled "first" has to publish on every open.
    from contextlib import ExitStack

    columns = defaultdict(list)
    servers = {}
    original = path.read_text()
    changed = alternative(original)
    previous = dict(os.environ)
    order = ["before", "first", "existing", "off"]
    with ExitStack() as opened:
        for label in order:
            store = root / label
            os.environ["XDG_CACHE_HOME"] = str(store)
            if label == "existing":
                subprocess.run([after / "cli", "run", path], timeout=30,
                               check=True, capture_output=True)
                prepared = files(store)
                assert len(prepared) == 1
            if label == "off":
                os.environ["YULANG_CACHE"] = "off"
            build = before if label == "before" else after
            servers[label] = opened.enter_context(Server(build / "yulang-lsp"))
        for key in ("XDG_CACHE_HOME", "YULANG_CACHE"):
            if key in previous:
                os.environ[key] = previous[key]
            else:
                os.environ.pop(key, None)
        for i in range(-1, n):
            if (root / "first").exists():
                shutil.rmtree(root / "first")
            # Rotate the order. Each server occupies each position equally
            # often in every four consecutive observations.
            labels = order[i % 4:] + order[:i % 4]
            for number, (event, text) in enumerate(
                [("didOpen", original), ("didChange", changed)], 1
            ):
                replies = []
                for label in labels:
                    s = servers[label]
                    cpu = s.cpu_ns()
                    start = time.perf_counter_ns()
                    replies.append(s.edit(path, event, number, text))
                    wall = (time.perf_counter_ns() - start) / 1e6
                    used = (s.cpu_ns() - cpu) / 1e6
                    if i >= 0:
                        columns[f"{label} {event}"].append((wall, used))
                assert all(r == replies[0] for r in replies)
                assert not any(m["params"]["diagnostics"] for m in replies[0])
                assert not files(root / "before") and not files(root / "off")
                assert files(root / "existing") == prepared
                if number == 1:
                    published = files(root / "first")
                    assert len(published) == 1
                else:
                    assert files(root / "first") == published
            for s in servers.values():
                s.edit(path, "didClose", 2)
    print("input", path.name, "wall / CPU ms, 4 LS, 1 CLI")
    summarize(columns)
    for label in ("before", "existing", "off"):
        ratios = [x[0]/y[0] for x, y in zip(columns["first didOpen"], columns[f"{label} didOpen"])]
        print("open first /", label, f"median pair {statistics.median(ratios):.3f}")


if __name__ == "__main__":
    if not __debug__ or sys.platform != "linux" or os.environ.get("YULANG_CACHE") == "off":
        raise SystemExit("Use Linux with assertions and the default cache enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["run", "edit", "cold", "open"])
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("paths", type=Path, nargs="+")
    parser.add_argument("-n", type=int, default=7)
    args = parser.parse_args()
    if args.n < 1:
        parser.error("-n must be positive")
    start = time.monotonic()
    for source in args.paths:
        with fixture(source) as (root, path):
            builds = args.before.resolve(), args.after.resolve()
            if args.mode == "open":
                openings(*builds, root, path, args.n)
            elif args.mode == "edit":
                edits(*builds, root, path, args.n)
            else:
                runs(*builds, root, path, args.n, cold=args.mode == "cold")
    print(f"Total {time.monotonic() - start:.2f} s")
