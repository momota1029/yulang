#!/usr/bin/env python3
"""Rebuild the exact repository import closure and replay the C673 AST theorem."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

TREE = "2f04d99a36301dc5135cb54c0d37ccefd314a414"
PIN = "39d92e1168f693ada2279980839238530bcaa731"
EQUIVALENT_LEAN_TREE_PIN = "5000431825d0f1bb0aac32d4f765054f8a57eaa2"
MODULE = "Yulang.I139DeclaredAstRelayAllRows673"
ANCHOR = "Yulang.CommonRowHeadSolver"
IMPORT = re.compile(rb"^(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+([^\r\n]+)", re.M)


def git(repo, *args):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    return subprocess.check_output(["git", "-C", str(repo), *args], env=env)


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def rel(mod, ext):
    return Path(*mod.split(".")).with_suffix(ext)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pinned_repo", type=Path)
    ap.add_argument("lean", type=Path, help="official Lean 4.35.0 executable")
    ap.add_argument("--source", type=Path, default=Path(__file__).resolve().parents[3] /
                    "lean" / rel(MODULE, ".lean"))
    ap.add_argument("--equivalent-lean-tree", action="store_true",
                    help="use the earlier commit with GitHub's same entire Lean tree")
    ap.add_argument("--old-audit-inputs", type=Path,
                    help="optional directory with the exact three pinned C672 sources")
    args = ap.parse_args()
    pin = EQUIVALENT_LEAN_TREE_PIN if args.equivalent_lean_tree else PIN
    lean = str(args.lean.resolve())
    ver = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.35\.0\b", ver):
        raise RuntimeError("needs exact version Lean 4.35.0")
    t = git(args.pinned_repo, "rev-parse", f"{pin}:lean").decode().strip()
    if t != TREE:
        raise RuntimeError(f"wrong Lean subtree: {t}")
    print(ver, flush=True)
    print(f"Lean subtree {t}; locally read pin {pin}; live I-139 pin {PIN}", flush=True)
    material = {}

    def visit(mod):
        if mod in material:
            return
        path = f"lean/{rel(mod, '.lean')}"
        data = git(args.pinned_repo, "show", f"{pin}:{path}")
        blob = git(args.pinned_repo, "rev-parse", f"{pin}:{path}").decode().strip()
        if git_blob(data) != blob:
            raise RuntimeError(f"source blob mismatch: {mod}")
        for line in IMPORT.findall(data):
            for name in re.split(rb"[ \t]+", line.split(b"--", 1)[0].strip()):
                if name.startswith(b"Yulang."):
                    visit(name.decode())
        material[mod] = (data, blob)

    visit(ANCHOR)
    print(f"Fresh repository dependency count: {len(material)}", flush=True)
    with tempfile.TemporaryDirectory(prefix="c673-lean-") as td:
        work = Path(td)
        sources = work / "src"
        objects = work / "obj"
        env = dict(os.environ, LEAN_PATH=str(objects))
        strict = [lean, f"--root={sources}", "-j", "1", "--trust=0",
                  "-DwarningAsError=true"]

        def put(mod, data):
            p = sources / rel(mod, ".lean")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
            return p

        def build(mod, data, *, emit=True, announce=True):
            p = put(mod, data)
            o = objects / rel(mod, ".olean")
            o.parent.mkdir(parents=True, exist_ok=True)
            fs = [*strict, "-o", str(o), str(p)]
            if not emit:
                fs = [*strict, str(p)]
            result = subprocess.run(fs, env=env, check=True, timeout=150,
                                    capture_output=True, text=True)
            if result.stderr:
                raise RuntimeError(result.stderr)
            if announce:
                print(result.stdout, end="", flush=True)
            return result.stdout

        for mod, (data, blob) in material.items():
            build(mod, data, announce=False)
            print(f"Strict dependency {mod} {blob}", flush=True)
        raw = args.source.read_bytes()
        print("Theorem module blob " + git_blob(raw), flush=True)
        audit = build(MODULE, raw)
        reports = re.findall(r"^'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                             audit, re.M)
        allowed = {"propext", "Quot.sound", "Classical.choice"}
        if len(reports) < 40 or not all(set(filter(None, x.replace(" ", "").replace("\n", "").split(","))) <= allowed
                                         for x in reports):
            raise RuntimeError("unexpected theorem axiom report")
        print(f"C673 audited declarations {len(reports)}: only standard axioms", flush=True)
        audit_src = args.source.parents[1] / "Audit" / "I139C673.lean"
        audit_raw = audit_src.read_bytes()
        print("Focused audit module blob " + git_blob(audit_raw), flush=True)
        focus = build("Audit.I139C673", audit_raw)
        focus_reports = re.findall(
            r"^'[^']+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", focus, re.M)
        if len(focus_reports) != 6 or not all(
            set(filter(None, x.replace(" ", "").replace("\n", "").split(","))) <= allowed
            for x in focus_reports
        ):
            raise RuntimeError("focused audit reported unexpected axioms")
        print(f"C673 consumer audit declarations {len(focus_reports)}: only standard axioms", flush=True)
        if args.old_audit_inputs:
            pin_files = (
                ("Yulang.I138AstRelayAllRows672", "I138AstRelayAllRows672.lean",
                 "fadf966ce165d11445ef07686d5271ad865377e2"),
                ("Fixtures", "Fixtures.lean", "1f65e0cb6ae9d1fb99b1ddfc0db225240d69859a"),
                ("Probes", "Probes.lean", "4a1d0e9021d14adab7116fccd94e381e9b90ff97"),
            )
            for m, name, expected in pin_files:
                raw = (args.old_audit_inputs / name).read_bytes()
                if git_blob(raw) != expected:
                    raise RuntimeError(f"old audit input changed: {name}")
                print(f"Unmodified C672 audit input {name} {expected}", flush=True)
                audit = build(m, raw)
                if "sorryAx" in audit:
                    raise RuntimeError(f"old audit axiom failure: {name}")
        print("C673 focused strict replay: PASS", flush=True)


if __name__ == "__main__":
    main()
