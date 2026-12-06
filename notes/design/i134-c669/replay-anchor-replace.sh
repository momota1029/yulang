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
d="$repo/notes/design/i134-c669"
timeout 750s bash "$d/replay-anchor-counts.sh" "$repo" "$rust" "$lean" "$out/counts" > "$out/prior.txt"
tail -1 "$out/prior.txt"
mkdir "$out/objects"
p="$out/counts/incremental/previous"
export LEAN_PATH="$out/objects:$out/counts/objects:$out/counts/incremental/objects:$p/objects:$p/maximum/objects:$p/maximum/anchor/objects:$p/maximum/anchor/prior/op/flow/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$d" -o "$out/objects/AnchorReplace669.olean" "$d/AnchorReplace669.lean" | tee "$out/audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$d" --run "$d/AnchorReplaceRuntime669.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==6
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==5 and all(x.startswith('PASS ') for x in r)
print('C669 anchor replacement PASS: 6 strict declarations, 5 controls; no I-134 freeze')
PY
