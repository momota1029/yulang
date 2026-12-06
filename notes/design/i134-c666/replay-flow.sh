#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY EMPTY_OUTPUT
[[ $# = 3 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i134-c666"
mkdir -p "$out/objects/Yulang"
export LEAN_PATH="$out/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
while read -r hash path mod; do
 test "$(git hash-object -- "$repo/$path")" = "$hash"
 case "$path" in lean/*) root="$repo/lean" ;; *) root="$repo/${path%/*}" ;; esac
 target=${mod//./\/}
 timeout 45s "$lean" "${flags[@]}" --root="$root" -o "$LEAN_PATH/$target.olean" "$repo/$path" > "$out/$mod.txt"
done < "$here/flow-pins.sha"
echo 'PASS exact five-module RowFlow/Effects kernel and three exact receipt dependencies'
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/FlowReceipt666.olean" "$here/FlowReceipt666.lean" | tee "$out/audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/FlowRuntime666.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
d=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'audit.txt').read_text(),re.M)
assert len(a)==8 and len({p for p,_ in a})==8
assert all({q.strip() for q in v.split(',') if q.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,v in a)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==6 and all(x.startswith('PASS ') for x in r)
print('C666 RowFlow preparation PASS: eight strict declarations and six solver controls; no I-134 freeze')
PY
