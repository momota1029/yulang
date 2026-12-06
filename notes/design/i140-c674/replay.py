#!/usr/bin/env python3
"""Focused replay for the fixed C674 fragment, not the aggregate package."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

TREE = "2f04d99a36301dc5135cb54c0d37ccefd314a414"
LOCAL_PIN = "5000431825d0f1bb0aac32d4f765054f8a57eaa2"
INTEGRATION = "d94aabbd11bebc24bc84df49ee577bd0ab92e119"
C673 = "7b8a75346d579e14df6c814d49800b5b7da0c081"
AUDIT = "Audit.I140C674"
NEW = {
    AUDIT,
    "Yulang.I140NamedScopeResolve674",
    "Yulang.I140NameResolutionExact674",
    "Yulang.I140WrittenPathAllRows674",
    "Yulang.I140FamilyNameIdentity674",
}
IMPORT = re.compile(rb"^(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+([^\r\n]+)", re.M)
STD = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_LINE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    re.M,
)

def validate_audit(out, expected_count):
    checks = AUDIT_LINE.findall(out)
    assert len(checks) == len(dict(checks)) == expected_count, checks
    assert all({x.strip() for x in s.split(",") if x.strip()} <= STD for _, s in checks), checks
    assert not AUDIT_LINE.sub("", out).strip(), out

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args],
                                   env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))

def sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def modpath(module, extension):
    return Path(*module.split(".")).with_suffix(extension)

def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("pinned_repo", type=Path)
    cmd.add_argument("lean", type=Path)
    cmd.add_argument("new_source_root", type=Path, help="candidate/public exact lean/ directory")
    cmd.add_argument("old_c673", type=Path, help="frozen public I139DeclaredAstRelayAllRows673.lean")
    cmd.add_argument("work", type=Path, help="new isolated directory created by this run")
    cmd.add_argument("--pin", default=INTEGRATION,
                     help="can also be the earlier locally retained equivalent entire Lean tree")
    cmd.add_argument("--prepare-only", action="store_true", help="stage exact focused Lake workspace")
    a = cmd.parse_args()
    T = git(a.pinned_repo, "rev-parse", f"{a.pin}:lean").decode().strip()
    assert T == TREE, T
    old = a.old_c673.read_bytes()
    assert sha(old) == C673
    a.work.mkdir(parents=True, exist_ok=False)
    d = a.work.resolve()
    sources = {}
    baseline = 0

    def visit(name):
        nonlocal baseline
        if name in sources:
            return
        path = modpath(name, ".lean")
        if name in NEW:
            bs = (a.new_source_root / path).read_bytes()
        elif name == "Yulang.I139DeclaredAstRelayAllRows673":
            bs = old
        else:
            bs = git(a.pinned_repo, "show", f"{a.pin}:lean/{path}")
            assert sha(bs) == git(a.pinned_repo, "rev-parse", f"{a.pin}:lean/{path}").decode().strip()
            baseline += 1
        for group in IMPORT.findall(bs):
            for v in group.split(b"--", 1)[0].split():
                if v.startswith((b"Yulang.", b"Audit.")):
                    visit(v.decode())
        sources[name] = bs

    visit(AUDIT)
    print(f"integration Lean tree {TREE}; retained pin {a.pin}", flush=True)
    print(f"{baseline} integration modules, one frozen C673 module, {len(NEW)} C674 files", flush=True)
    for name, bs in sources.items():
        p = d / modpath(name, ".lean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(bs)
        print(f"SOURCE {sha(bs)} {name}", flush=True)
    for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        data = git(a.pinned_repo, "show", f"{a.pin}:lean/{f}")
        assert sha(data) == git(a.pinned_repo, "rev-parse", f"{a.pin}:lean/{f}").decode().strip()
        (d / f).write_bytes(data)
    if a.prepare_only:
        return

    obj = d / "obj"
    lean = str(a.lean.resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
    print(version, flush=True)
    strict = [lean, f"--root={d}", "-j", "1", "--trust=0", "-DwarningAsError=true"]
    env = dict(os.environ, LEAN_PATH=str(obj))
    for name in sources:
        output = obj / modpath(name, ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        r = subprocess.run(strict + ["-o", str(output), str(d / modpath(name, ".lean"))],
                           capture_output=True, text=True, env=env, check=False)
        if r.returncode:
            print(r.stdout + r.stderr, end="", flush=True)
            raise RuntimeError(f"{name} exit {r.returncode}")
        assert not r.stderr, (name,r.stderr)
        if name == "Yulang.I139DeclaredAstRelayAllRows673":
            validate_audit(r.stdout, 50)
            print("Frozen C673 audit: 50 queries, standard axioms only", flush=True)
        elif name == AUDIT:
            audit = r.stdout
        else:
            assert not r.stdout, (name, r.stdout)
    validate_audit(audit, 22)
    print(audit, end="", flush=True)
    print("PASS: all focused imports built afresh; 22 audited declarations", flush=True)

if __name__ == "__main__":
    main()
