#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY VERIFIED_C661_OUTPUT NEW_DIR
[[ $# == 5 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
base=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c662"
bash "$here/replay.sh" "$repo" "$lean" "$base" "$out/core" | tee "$out/primary.log"
bash "$here/replay-addons.sh" "$repo" "$lean" "$out/core" "$base" "$out/addons" | tee "$out/addons.log"
export LEAN_PATH="$out/core/objects"
flags=(--root="$here" -j 1 --trust=0 -DwarningAsError=true)
python3 "$here/verify-operator-row.py" "$rust/lexical/operator_scan.rs" | tee "$out/operator-pin.log"
timeout 55s "$lean" "${flags[@]}" "$here/OperatorRow662.lean" | tee "$out/operator-audit.log"
python3 "$here/verify-comment-body.py" "$rust/lexical/lexer.rs" "$rust/lexical/trivia.rs" | tee "$out/comment-pins.log"
timeout 55s "$lean" "${flags[@]}" "$here/CommentBody662.lean" | tee "$out/comment-audit.log"
python3 - "$out" <<'PY'
from pathlib import Path
from sys import argv
import re
r=Path(argv[1])
roots=[(r/"operator-audit.log",3),(r/"comment-audit.log",7)]
for path, n in roots:
    a=re.findall(r"depends on axioms: \[([^\]]*)\]",path.read_text())
    assert len(a)==n, (path,n,len(a))
    assert all({b.strip() for b in c.split(",") if b.strip()}
               <= {"propext","Classical.choice","Quot.sound"} for c in a)
assert "PASS 39 unique C662 declarations audited" in (r/"primary.log").read_text()
assert "C662 addon PASS: fifteen audited declarations" in (r/"addons.log").read_text()
print("C662 I-137: 64 scoped Lean declarations audited; not a Rust execution")
PY
