#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT
[[ $# = 4 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c666"
timeout 260s bash "$here/replay-owner-shape.sh" "$repo" "$rust" "$lean" "$out/shape" > "$out/shape-prior.txt"
timeout 200s bash "$here/replay-observation.sh" "$repo" "$rust" "$lean" "$out/observation" > "$out/obs-prior.txt"
tail -1 "$out/shape-prior.txt"
tail -1 "$out/obs-prior.txt"
export LEAN_PATH="$out/shape/selection/rank/coords:$out/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$out/shape/selection/rank/coords/HeldRoot666.olean" "$here/HeldRoot666.lean" | tee "$out/root.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/HeldRootRuntime666.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'root.txt').read_text(),re.M)
assert len(a)==len({k for k,v in a})==1
assert all({x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for k,v in a)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C666 held root PASS: one additional strict declaration and eight comparisons; no fresh Rust')
PY
