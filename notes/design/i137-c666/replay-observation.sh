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
obs="$repo/lean/Yulang/I137C662Observer.lean"
test "$(git hash-object -- "$obs")" = ee8b87269ce6301b47b267918ced469b84df31a6
test "$(git hash-object -- "$rust/expression/required_operand.rs")" = 05ecc7e0bea34adb25b46cfbaf47145ee28d50f7
test "$(head -1 "$obs")" = 'import Yulang.I137C662Seal'
timeout 150s bash "$here/replay-extents.sh" "$repo" "$rust" "$lean" "$out/extent" > "$out/prior.txt"
tail -1 "$out/prior.txt"
mkdir -p "$out/source/Yulang" "$out/extent/objects/Yulang"
{ printf 'import Std\n'; tail -n +2 "$obs"; } > "$out/source/Yulang/I137C662Observer.lean"
export LEAN_PATH="$out/extent/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${f[@]}" --root="$out/source" -o "$LEAN_PATH/Yulang/I137C662Observer.olean" "$out/source/Yulang/I137C662Observer.lean"
for n in ItemObservation666 MissingChoice666; do
 timeout 45s "$lean" "${f[@]}" --root="$here" -o "$LEAN_PATH/$n.olean" "$here/$n.lean" | tee "$out/$n.txt"
done
echo 'PASS exact original observer declaration body and pinned Rust operand source'
timeout 45s "$lean" "${f[@]}" --root="$here" --run "$here/ObservationRuntime666.lean" "$repo/notes/design/i137-c661/fixtures/reserved-argument.yu" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1]); seen=set()
for n,d in (('ItemObservation666',5),('MissingChoice666',3)):
 a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/(n+'.txt')).read_text(),re.M)
 assert len(a)==d
 for k,v in a:
  assert k not in seen and {q.strip() for q in v.split(',') if q.strip()} <= {'propext','Classical.choice','Quot.sound'}
  seen.add(k)
l=(p/'runtime.txt').read_text().splitlines()
assert len(l)==4 and all(x.startswith('PASS ') for x in l)
print('C666 observation PASS: eight additional strict declarations and four comparisons; no fresh Rust')
PY
