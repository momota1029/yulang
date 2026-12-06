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
timeout 480s bash "$d/replay-maximal-lift.sh" "$repo" "$rust" "$lean" "$out/maximum" > "$out/prior.log"
tail -1 "$out/prior.log"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/maximum/objects:$out/maximum/anchor/objects:$out/maximum/anchor/prior/op/flow/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$d" -o "$out/objects/MaximalFlow668.olean" "$d/MaximalFlow668.lean" | tee "$out/audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$d" --run "$d/MaximalFlowRuntime668.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==8
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==5 and all(x.startswith('PASS ') for x in r)
print('C668 maximal flow PASS: eight strict declarations and five Lean controls; no I-134 freeze')
PY
