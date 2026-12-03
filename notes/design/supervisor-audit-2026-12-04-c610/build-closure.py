"""Build the C610 audit import closure from an archived source tree.

Reuse prior audit objects only for unchanged source with reusable imports.
Invoke from any directory with Python 3, Git, and the pinned Lean toolchain.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import subprocess
import time

audit = Path(__file__).resolve().parent
lean = audit / "snapshot" / "lean"
repo = Path("/home/momota1029/yulang")
baseline = Path("/home/momota1029/rust/yulang-verify-dots")
baseline_commit = "5cf66cabdf9fbd0efd51ee21375704f38c031a06"
target_commit = "0109d8750"
old_objects = baseline / "lean" / ".lake" / "build" / "lib" / "lean"
objects = audit / "objects"
tool = ["lean", "-j", "1", "--trust=0", "-DwarningAsError=true"]
env = {**os.environ, "LEAN_PATH": str(objects)}
roots = ("Audit.Cycle610", "Audit.Cycle610ByteReplay", "Audit.Cycle610FrozenI116")
imports = {}
reused = set()
built = set()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()


def source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def dependencies(module):
    if module not in imports:
        data = (lean / source(module)).read_text()
        direct = set()
        for match in re.finditer(r"^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)", data, re.M):
            for candidate in match[1].split("--", 1)[0].split():
                if (lean / source(candidate)).is_file():
                    direct.add(candidate)
        imports[module] = direct
        for item in direct:
            dependencies(item)


def build(module):
    started = time.monotonic()
    path = source(module).with_suffix(".olean")
    output = objects / path
    output.parent.mkdir(parents=True, exist_ok=True)
    cached = old_objects / path
    if (source(module).as_posix() not in changed and imports[module] <= reused
            and cached.is_file()):
        for item in cache_files.get(cached, ()):
            link = output.parent / item.name
            if not link.is_symlink():
                link.symlink_to(item)
        return module, True, time.monotonic() - started
    result = subprocess.run(tool + ["--root=.", "-o", str(output), str(source(module))],
                            cwd=lean, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.stdout:
        print(f"--- {module} ---\n{result.stdout}", flush=True)
    result.check_returncode()
    return module, False, time.monotonic() - started


assert git(baseline, "rev-parse", "HEAD") == baseline_commit
assert not git(baseline, "status", "--porcelain", "--untracked-files=no")
changed = {name.removeprefix("lean/") for name in
           git(repo, "diff", "--name-only", baseline_commit, target_commit, "--", "lean").splitlines()}
print(f"baseline {baseline_commit}; target {git(repo, 'rev-parse', target_commit)}", flush=True)
print(subprocess.check_output(["lean", "--version"], cwd=lean, text=True).strip(), flush=True)
for root in roots:
    dependencies(root)
print(f"{len(imports)} modules in import closure", flush=True)
cache_files = {}
for item in old_objects.rglob("*.olean*"):
    base = item.with_name(item.name.split(".olean", 1)[0] + ".olean")
    cache_files.setdefault(base, []).append(item)
pending = set(imports)
running = set()
with ThreadPoolExecutor(max_workers=3) as executor:
    while pending or running:
        ready = sorted(module for module in pending if imports[module] <= built)
        for module in ready:
            pending.remove(module)
            running.add(executor.submit(build, module))
        if not running:
            raise RuntimeError(f"unresolved imports: {sorted(pending)}")
        done, running = wait(running, return_when=FIRST_COMPLETED)
        for job in done:
            module, cached, seconds = job.result()
            if cached:
                reused.add(module)
            else:
                print(f"built {module} ({seconds:.1f}s)", flush=True)
            built.add(module)
print(f"PASS: {len(built)} modules, {len(reused)} reused, {len(built - reused)} rebuilt", flush=True)
