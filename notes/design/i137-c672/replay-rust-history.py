#!/usr/bin/env python3
"""Immutable Git object comparison; does not execute or download Rust."""
import os
import pathlib
import subprocess
import sys

AUDIT_ROOT = "1258475ea30ce155b49846f96b4a588a854902c7"
AUDIT = "2920d13ef39eb8e40a2534c6cd782136533f5e5b"
CURRENT = "5000431825d0f1bb0aac32d4f765054f8a57eaa2"
ARCHIVED_PUBLIC = "e6bdab26ea1c7767eaadc4b89bbf67018ae19705"
BUILD = {
    "crates": "46fd79f708469b731bd43a76e7e7fb74b92bab22",
    "crates/yu-syntax": "7cfc444e8460433cf5c08bdd87410fd50e96eaa5",
    "crates/chasa-recover": "3a97e5ed8b73458751c4fb5f8852ee8ec094334e",
    "tools": "2fb9ee6c77a2e20bac8d8e5d72483e3bb6b12b1a",
    "tools/xtask": "a44eaa651adac627d5aeb320220e6fb2a824a505",
    "Cargo.toml": "8588d03024bb13a5ec05b6f7a75761ec51ff79d2",
    "Cargo.lock": "41e3d443911bd760f75d7e06921d9cbca8304464",
    ".cargo": "3bcee01182baf37a3d600c15d63b96dd7d717b28",
}
assert len(sys.argv) == 2, "pass Git repository that contains all four reviewed commits"
repo = pathlib.Path(sys.argv[1]).resolve()
here = pathlib.Path(__file__).resolve().parent

def git(*args):
    return subprocess.check_output(["git", "-C", str(repo), *args], env={**os.environ,"GIT_NO_LAZY_FETCH":"1"}).decode().strip()

def rows(commit):
    s = git("ls-tree", "-r", commit, "--", "crates/yu-syntax", "crates/chasa-recover",
            "Cargo.toml", "Cargo.lock", ".cargo/config.toml")
    return {path: identity.split()[2] for line in s.splitlines() for identity,path in [line.split("\t",1)]}

for pin in (AUDIT_ROOT, AUDIT, CURRENT):
    for path, sha in BUILD.items():
        assert git("rev-parse", f"{pin}:{path}") == sha, (pin,path)
    print(f"PASS {pin} same eight pinned workspace objects")
assert git("rev-parse", f"{AUDIT}^") == AUDIT_ROOT
assert git("diff-tree","--no-commit-id","--name-only","-r",AUDIT,CURRENT) == "notes/plan/dots-inbox.md"
print("PASS independent audit to current integration changes only the inbox")
manifest = [line.split("\t",1) for line in (here/"rust-audit-pinned-files.tsv").read_text().splitlines()]
assert len(manifest) == 10
for sha,path in manifest:
    assert git("rev-parse",f"{AUDIT}:{path}") == git("rev-parse",f"{CURRENT}:{path}") == sha, path
print("PASS eight original probe input blobs and two audit/probe text blobs")
old,current = rows(ARCHIVED_PUBLIC),rows(CURRENT)
changed = sorted(p for p in old.keys()&current.keys() if old[p] != current[p])
same = sorted(p for p in old.keys()&current.keys() if old[p] == current[p])
added = sorted(current.keys()-old.keys())
removed = sorted(old.keys()-current.keys())
assert (len(same),len(changed),len(added),len(removed)) == (152,44,2,0)
for key in ["lexical/lexer.rs","lexical/trivia.rs","expression/operator_chain.rs","cursor/recovery/emit.rs"]:
    assert f"crates/yu-syntax/src/{key}" in changed
for key in ["full_parse.rs","structural_diagnostic.rs","syntax_environment.rs"]:
    assert f"crates/yu-syntax/src/{key}" in same
print("PASS archived public to current Rust inventory: 152 identical, 44 changed, 2 added, none removed")
print("RUST CLAIM LIMIT: historical coarse observer only, no new native comparison or Rust execution")
