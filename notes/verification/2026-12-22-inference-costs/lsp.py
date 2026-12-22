"""Compare two actual stdio servers. Run under timeout on Linux."""
import argparse
import json
import os
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


class Server:
    def __init__(self, executable):
        self.process = subprocess.Popen(
            [executable], stdin=subprocess.PIPE, stdout=subprocess.PIPE
        )
        self.number = 0
        self.pending = []
        self.proc = Path("/proc") / str(self.process.pid)

    def send(self, method, params, number=None):
        frame = dict(jsonrpc="2.0", method=method, params=params)
        if number is not None:
            frame["id"] = number
        body = json.dumps(frame, ensure_ascii=False, separators=(",", ":")).encode()
        stream = self.process.stdin
        stream.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
        stream.flush()

    def receive(self):
        stream = self.process.stdout
        size = None
        while True:
            line = stream.readline()
            if not line:
                raise EOFError(self.process.poll())
            if line == b"\r\n":
                break
            if line.startswith(b"Content-Length:"):
                size = int(line.split()[1])
        assert size is not None
        return json.loads(stream.read(size))

    def query(self, method, params):
        self.number += 1
        self.send(method, params, self.number)
        while True:
            frame = self.receive()
            if frame.get("id") == self.number:
                assert "error" not in frame, frame
                return frame["result"]
            self.pending.append(frame)

    def __enter__(self):
        try:
            self.query("initialize", {"capabilities": {}})
            self.send("initialized", {})
            return self
        except BaseException:
            self.stop()
            raise

    def stop(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
        self.process.stdin.close()
        self.process.stdout.close()

    def __exit__(self, kind, *rest):
        try:
            if kind is None:
                self.query("shutdown", {})
                self.send("exit", {})
                self.process.stdin.close()
                assert self.process.wait(timeout=10) == 0
        finally:
            self.stop()

    def ids(self, path):
        return {"textDocument": {"uri": path.absolute().as_uri()}}

    def edit(self, path, mode, version=1, text=None):
        params = self.ids(path)
        if mode == "didOpen":
            params["textDocument"].update(languageId="yulang", text=text, version=version)
        elif mode == "didChange":
            params["textDocument"]["version"] = version
            params["contentChanges"] = [{"text": text}] if isinstance(text, str) else [text]
        self.send("textDocument/" + mode, params)
        # The server handles frames in order. Wait for analysis even when it
        # doesn't need to send another diagnostics notification.
        self.query("textDocument/hover", dict(self.ids(path), position=pos(99999999, 0)))
        notes, self.pending = self.pending, []
        return notes

    def cpu_ns(self):
        # Include the server thread, excluding the Python client.
        return sum(int(f.read_text().split()[0]) for f in (self.proc / "task").glob("*/schedstat"))

    def rss_mib(self, field="VmRSS"):
        return int((self.proc / "status").read_text().split(field + ":")[1].split()[0]) / 1024


def pos(line, column):
    return {"line": line, "character": column}


def revisions():
    """Exercise late bindings, callback sites and errors in an unreferenced declaration."""
    common = (
        "pub cost x = x+1\n"
        "pub twice f x = f (f x)\n"
        "pub metric x = {value:cost x,valid:true}\n"
        "pub pass(x: 'a): 'a = x\n"
    )
    for body in [
        common,
        common.replace("+1", "+2"),
        common + "pub add x = x+seed\nmy seed = {say 2; 2+1}\n",
        common + "pub least(xs: list float) = xs.fold xs[0] (\\a x -> if x<a: x else: a)\n",
        common + "pub local xs =\n  my inner n x = cost (n+x)\n  xs.fold 0 inner\n",
        common + 'my bad(x: int): int = "oops"\n',
        common + "pub last x = ($oops, x)\n",
        common,
    ]:
        for extra, call in [
            ("", "metric 3"),
            ("my zero = 1\n", "cost zero"),
            ("my use_it x = cost (x+seed)\nmy seed = 1\n", "use_it 2"),
            ("my use_it x = cost (x+seed)\nmy seed = 1+2\n", "use_it 2"),
            ("my ui(x: 'a): 'a = pass x\n", "ui 2"),
            ("my rec n = if n <= 0: 0 else: rec (n-1)\n", "rec (cost 1)"),
            ("my answer = (metric 2).value\n", "cost answer"),
            ("my v = [2,3]\n", "v.fold 0 (\\a x -> cost (a+x))"),
            ("my ui n =\n    my inner x = cost x\n    inner n\n", "ui 2"),
            ("my ui x = (metric x).value\n", "ui 4"),
        ]:
            for expr in [
                call, "pass true", call, "cost true", "cost missing",
                "(metric 4).value", "twice cost 3", "say (", call,
            ]:
                yield body, f"use mod tools::*\n{extra}say: {expr}\n"


def check(servers, folder):
    """All diagnostics and query results must agree, including failed edits."""
    entry = folder / "main.yu"
    dependency = folder / "cost.yu"
    body = "pub cost x = x+1\npub metric x = {value:cost x, ok:true}\n"
    source = "use mod cost::*\nmy xs = [1,2]\nsay: (metric 3).value\n"
    dependency.write_text(body)
    counts = {"edits": 0, "queries": 0}

    def edit(*args):
        left, right = (s.edit(*args) for s in servers)
        assert left == right, (args, left, right)
        counts["edits"] += 1
        return [d for m in left for d in m["params"]["diagnostics"]]

    def compare(path, line, column, complete=False):
        methods = ["hover", "definition", "references", "semanticTokens/full", "documentSymbol"]
        if complete:
            methods.append("completion")
        for method in methods:
            params = dict(servers[0].ids(path), position=pos(line, column))
            if method == "references":
                params["context"] = {"includeDeclaration": True}
            left, right = (s.query("textDocument/" + method, params) for s in servers)
            assert left == right, (path, method, left, right)
            counts["queries"] += 1

    assert not edit(entry, "didOpen", 1, source)
    compare(entry, 2, 7)
    assert not edit(entry, "didChange", 2, {
        "range": {"start": pos(2, 13), "end": pos(2, 14)}, "text": "42"
    })
    compare(entry, 2, 18, True)
    assert edit(entry, "didChange", 3, source.replace("metric 3", "metric true"))
    compare(entry, 2, 8)
    assert not edit(entry, "didChange", 4, source)
    edit(dependency, "didOpen", 1, body)
    compare(dependency, 1, 23, True)
    invalid = body + 'my unused(x: int): int = "no"\n'
    for version, replacement in enumerate([invalid, body, body.replace("+1", "+2")], 2):
        edit(dependency, "didChange", version, replacement)
        compare(entry, 2, 8)
        dependency.write_text(replacement)
        edit(dependency, "didSave")
        compare(entry, 2, 8)
    nested = folder / "cost" / "mod.yu"
    nested.parent.mkdir()
    nested.write_text(body)
    edit(nested, "didOpen", 1, body)
    assert edit(nested, "didSave")
    edit(nested, "didClose")
    nested.unlink()
    edit(dependency, "didSave")
    compare(entry, 2, 16, True)
    edit(dependency, "didClose")
    edit(entry, "didClose")
    # Even an unreferenced declaration can invalidate a successful
    # revision. Hold the path, size and mtime fixed across replacements.
    stable = folder / "stable.yu"
    valid = body + "my unused(x: int): int = 123\n"
    stable.write_text(valid)
    stamp = stable.stat()
    for version, rhs in enumerate(["123", "124", '"x"', "123", '"y"', "123"], 1):
        stable.write_text(valid.replace("123", rhs))
        os.utime(stable, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        current = stable.stat()
        assert (stamp.st_size, stamp.st_mtime_ns) == (current.st_size, current.st_mtime_ns)
        text = source.replace("mod cost", "mod stable").replace("metric 3", f"metric {version}")
        error = edit(entry, "didOpen" if version == 1 else "didChange", version, text)
        assert bool(error) == rhs.startswith('"'), (rhs, error)
        compare(entry, 2, 7)
    edit(entry, "didClose")
    # A function in the edited entry, a forward constant, and a change
    # in the base of all dependency symbols. Also shift all byte offsets.
    wrap = "use mod cost::*\nmy wrap n = cost (n+seed)\nmy seed = 1\nsay: wrap 4\n"
    for version, (text, error) in enumerate([
        (wrap, False),
        (wrap.replace("wrap 4", "wrap 112"), False),
        (wrap.replace("seed = 1", "seed = false"), True),
        (wrap.replace("wrap 4", "wrap 2"), False),
        (wrap.replace("cost (", "missing ("), True),
        (wrap.replace("n+seed", "n-seed"), False),
        ("\n" + wrap, False),
        (source, False),
    ], 1):
        assert bool(edit(entry, "didOpen" if version == 1 else "didChange",
                         version, text)) == error, text
        compare(entry, 1 + int(text.startswith("\n")), 14)
        compare(entry, len(text.splitlines()) - 1, 6, version == 4)
    edit(entry, "didClose")
    for namespace, expr, mark in [
        ("std::stats::*", "mean xs", "mean"),
        ("std::stats::methods::*", "xs.mean", "mean"),
    ]:
        for i, rhs in enumerate(["[2,3,4]", "[3,4]", "true", "[1,2,3]"], 1):
            program = f"use {namespace}\nmy xs = {rhs}\nsay: {expr}\n"
            edit(entry, "didOpen" if i == 1 else "didChange", i, program)
            compare(entry, 2, program.splitlines()[2].index(mark) + 2, i == 4)
        edit(entry, "didClose")
    previous = None
    for version, (body, text) in enumerate(revisions(), 1):
        if previous != body:
            (folder / "tools.yu").write_text(body)
            previous = body
        edit(entry, "didOpen" if version == 1 else "didChange", version, text)
        compare(entry, len(text.splitlines()) - 1, 6)
    edit(entry, "didClose")
    print(counts)


def statistics_edits(servers, inputs):
    """Cycle through the guide and all method batches in one open buffer."""
    entry = inputs / "statistics.yu"
    version = 0
    for folder in ("guide", "batches"):
        paths = sorted((inputs / folder).glob("*.yu"))
        assert paths, folder
        snapshots = []
        for path in paths:
            source = path.read_text()
            for text in (source, source + "\nsay: 0\n", source):
                version += 1
                mode = "didOpen" if version == 1 else "didChange"
                left, right = (s.edit(entry, mode, version, text) for s in servers)
                assert left == right, (path, version, left, right)
                for method in ("semanticTokens/full", "documentSymbol"):
                    left, right = (s.query("textDocument/" + method, s.ids(entry)) for s in servers)
                    assert left == right, (path, version, method)
                snapshots.append(tuple(s.rss_mib() for s in servers))
        print(folder, len(paths), "programs", version, "revisions so far", flush=True)
        for role, server, samples in zip(["before", "after"], servers, zip(*snapshots)):
            print(role, "RSS MiB median/min/max, process high-water mark",
                  *(f"{value:.2f}" for value in (
                      statistics.median(samples), min(samples), max(samples), server.rss_mib("VmHWM")
                  )), flush=True)
    left, right = (s.edit(entry, "didClose") for s in servers)
    assert left == right, (left, right)


def retention(servers, path):
    """Measure one open document through hits, invalidations and failures."""
    source = path.read_text()
    assert "my base = 1" in source and "score [1,2,3]" in source
    for version in range(1, 257):
        base = 1 + (version - 1) // 4 % 9
        expr = "unknown" if version % 16 == 15 else f"[1,2,{version}]"
        text = source.replace("my base = 1", f"my base = {base}").replace("[1,2,3]", expr)
        mode = "didOpen" if version == 1 else "didChange"
        left, right = (s.edit(path, mode, version, text) for s in servers)
        assert left == right, (version, left, right)
        assert any(m["params"]["diagnostics"] for m in left) == (expr == "unknown"), version
        if version in (1, 16, 32, 64, 128, 256):
            print(version, *(f"{s.rss_mib():.2f}" for s in servers), flush=True)
    left, right = (s.edit(path, "didClose") for s in servers)
    assert left == right, (left, right)
    print("closed", *(f"{s.rss_mib():.2f}" for s in servers))


def alternative(text):
    for before, after in [("1,2,3", "1,2,6"), ("2,3,4", "2,3,6"), ("bump 39", "bump 38")]:
        if before in text:
            return text.replace(before, after, 1)
    raise ValueError("Choose an input with an editable list or bump call")


def measure(servers, path, n):
    original = path.read_text()
    changed = alternative(original)
    samples = {m: [[], []] for m in ("didOpen", "didChange")}

    def pair(index, mode, version, text):
        events = []
        for j in (0, 1) if index % 2 == 0 else (1, 0):
            s = servers[j]
            cpu = s.cpu_ns()
            wall = time.perf_counter_ns()
            notes = s.edit(path, mode, version, text)
            elapsed = time.perf_counter_ns() - wall
            used = s.cpu_ns() - cpu
            events.append(notes)
            if index >= 0:
                samples[mode][j].append([used / 1e6, elapsed / 1e6, s.rss_mib()])
        assert events[0] == events[1], (path, version, events)
        assert not any(m["params"]["diagnostics"] for m in events[0]), events

    for i in range(-1, n):
        pair(i, "didOpen", 1, original)
        if i != n - 1:
            for server in servers:
                server.edit(path, "didClose")
    for i in range(-1, n):
        pair(i, "didChange", i + 3, original if i % 2 == 0 else changed)
    for server in servers:
        server.edit(path, "didClose")
    for mode, versions in samples.items():
        print(path.name, mode, "CPU ms, wall ms, RSS MiB", flush=True)
        for role, rows in zip(["before", "after"], versions):
            print(role, *(f"{statistics.median(x):.2f}[{min(x):.2f},{max(x):.2f}]"
                          for x in zip(*rows)), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable comparison checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before")
    parser.add_argument("after")
    parser.add_argument("paths", type=Path, nargs="*")
    parser.add_argument("-n", type=int, default=3)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--retention", type=Path, help="path of generated wrapper.yu")
    modes.add_argument("--statistics", type=Path, help="inputs directory for additional edits")
    args = parser.parse_args()
    if args.paths and (args.statistics or args.retention):
        parser.error("choose timing inputs or a check mode")
    if args.n < 1:
        parser.error("-n must be positive")
    with Server(args.before) as a, Server(args.after) as b:
        if args.retention:
            retention([a, b], args.retention)
        elif args.statistics:
            statistics_edits([a, b], args.statistics)
        elif args.paths:
            for path in args.paths:
                measure([a, b], path, args.n)
        else:
            with tempfile.TemporaryDirectory() as temp:
                check([a, b], Path(temp))
