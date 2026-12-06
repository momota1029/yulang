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
d="$repo/notes/design/i134-c668"
timeout 420s bash "$d/replay-anchored-operation.sh" "$repo" "$rust" "$lean" "$out/anchor" > "$out/prior.log"
tail -1 "$out/prior.log"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/anchor/objects:$out/anchor/prior/op/flow/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$d" -o "$out/objects/MaximalLift668.olean" "$d/MaximalLift668.lean" | tee "$out/audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$d" --run "$d/MaximalLiftRuntime668.lean" | tee "$out/runtime.txt"
timeout 60s python3 "$d/exhaustive-anchored.py" | tee "$out/exhaustive.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==9
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==5 and all(x.startswith('PASS ') for x in r)
e=(o/'exhaustive.txt').read_text().splitlines()
assert len(e)==2 and all(x.startswith('PASS ') for x in e)
print('C668 maximal lift PASS: nine strict declarations, five Lean controls and exhaustive independent set check; no I-134 freeze')
PY
