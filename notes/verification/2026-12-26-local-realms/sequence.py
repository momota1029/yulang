"""Compare a sequence of CLI operations with per-entry pins in memory.

Run with Python 3.10+ and the path of a native yulang binary. Only the
temporary project, library and cache can be written by the probe.
"""
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile


ENTRIES = ("docs/report.yu", "trial/report.yu", "paper.yu")
INSTALL = {
    0: "1.9.2", 2: "1.9.12", 8: "1.9.13", 12: "1.10.0", 15: "2.0.0",
    24: "2.1.1", 31: "1.9.20", 36: "1.11.0", 42: "2.1.2",
}
COMMANDS = {
    "run": ["run"], "keep": ["run", "--lock"], "lock": ["lock"],
    "check": ["check"], "fail": ["run", "--lock"],
    "invalid": ["lock", "--update"], "refresh": ["lock", "--update"],
}


def operations():
    # A pinned report, an opted-in empty report, and an untracked report.
    # Revisit the same routes after installing releases and after failures.
    repeated = ["v1.9", "v1.9.2", "v1.9"]
    yield from [
        (0, ["v1.9"], "lock"), (1, [], "keep"), (2, ["v1.9"], "run"),
        (0, ["v1.9"], "run"), (0, repeated, "run"), (1, ["v1.9"], "run"),
        (2, ["v1.9"], "check"), (2, ["v1"], "keep"), (0, repeated, "fail"),
        (0, repeated, "refresh"), (1, [], "run"), (1, ["v1.9"], "run"),
        (2, ["v1"], "invalid"), (2, ["v1"], "run"), (2, ["v1"], "refresh"),
    ]
    rng = random.Random(261226)
    for _ in range(35):
        index = rng.randrange(3)
        ranges = rng.choices(["", "v1", "v1.9", "v1.9.2", "v1.10", "v2"], k=rng.randrange(4))
        yield index, ranges, rng.choice(["run", *COMMANDS])


def snapshot_digest(path):
    digest = hashlib.sha256(b"Yulang realm v3\0")
    for block in (b"local/theme", b"colors.yu", (path / "colors.yu").read_bytes(),
                  b"realm.toml", (path / "realm.toml").read_bytes()):
        digest.update(len(block).to_bytes(8, "little"))
        digest.update(block)
    return digest.hexdigest()


def source(ranges, action):
    uses = [f"use local/theme/colors::palette as key{i} {q}".rstrip() for i, q in enumerate(ranges)]
    if action == "fail":
        body = ["say: 1 / 0"]
    elif action == "invalid":
        body = ["my bad:int = false"]
    else:
        body = [f"say key{i}" for i in range(len(ranges))] or ["say 0"]
    return "\n".join(uses + body) + "\n"


def verify(exe, root, cache):
    env = dict(os.environ, YULANG_LIB_DIR=str(root / "lib"), HOME=str(root / "home"),
               LOCALAPPDATA=str(root / "cache"), XDG_CACHE_HOME=str(root / "cache"))
    if cache:
        env.pop("YULANG_CACHE", None)
    else:
        env["YULANG_CACHE"] = "off"

    def call(*args, ok=True):
        result = subprocess.run([exe, *args], cwd=root, env=env, capture_output=True,
                                text=True, timeout=20)
        assert (result.returncode == 0) == ok, (step, args, result)
        return result.stdout

    (root / "realm.toml").write_text('[realm]\nname="work"\n', encoding="utf-8")
    src = root / "src"
    src.mkdir()
    lock = root / "yulang.lock"
    installed = {}
    pins = {}
    for step, (i, ranges, action) in enumerate(operations()):
        if step in INSTALL:
            version = INSTALL[step]
            rank = tuple(map(int, version.split(".")))
            value = 10000 * rank[0] + 100 * rank[1] + rank[2]
            manifest = f'[realm]\nname="theme"\nversion="{version}"\n'
            (src / "realm.toml").write_text(manifest, encoding="utf-8")
            (src / "colors.yu").write_text(f"pub palette = {value}\n", encoding="utf-8")
            call("realm", "install", "src")
            digest = snapshot_digest(root / "lib/realms/local/theme" / version)
            installed[rank] = value, dict(name="theme", version=version,
                                          sha256=digest, bands=["colors"])

        entry = ENTRIES[i]
        path = root / entry
        path.parent.mkdir(exist_ok=True)
        path.write_text(source(ranges, action), encoding="utf-8")
        chosen = {}
        output = []
        for q in ranges:
            prefix = tuple(map(int, q[1:].split("."))) if q else ()
            latest = max(v for v in installed if v[:len(prefix)] == prefix)
            previous = pins.get(entry, {}).get(q)
            rank = latest if previous is None or action == "refresh" else previous
            chosen[q] = rank
            output.append(str(installed[rank][0]) + "\n")

        before = lock.read_bytes() if lock.exists() else None
        ok = action not in {"fail", "invalid"}
        actual = call(*COMMANDS[action], entry, ok=ok)
        expected = "".join(output) or "0\n"
        assert actual == (expected if action in {"run", "keep"} else ""), (step, actual)
        if action in {"keep", "lock", "refresh"} or (action == "run" and entry in pins):
            pins[entry] = chosen
        else:
            assert before == (lock.read_bytes() if lock.exists() else None), step

        entries = {
            key: {f"local/theme {q}".rstrip(): installed[v][1] for q, v in record.items()}
            for key, record in pins.items()
        }
        data = json.loads(lock.read_bytes())
        assert data == {"format": 1, "entries": entries}, (step, action, data, entries)
    print(f"cache={cache}: {step + 1} operations, {len(ENTRIES)} entries, {len(installed)} releases OK")


if __name__ == "__main__":
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("usage: python3 sequence.py PATH_TO_YULANG (assertions enabled)")
    binary = Path(sys.argv[1]).resolve(strict=True)
    for enabled in (True, False):
        with tempfile.TemporaryDirectory() as tmp:
            verify(binary, Path(tmp), enabled)
