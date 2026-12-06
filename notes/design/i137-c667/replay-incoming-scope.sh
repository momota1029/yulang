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
d="$repo/notes/design/i137-c667"
old="$repo/notes/design/i137-c661/fixtures"
quoted="$repo/notes/design/i137-c662/fixtures/quoted-punctuation.yu"
test "$(git hash-object -- "$repo/lean/Yulang/I137C661Prefix.lean")" = 5cec9c853974a6f0cc7000ca8ff58abb172121d7
test "$(git hash-object -- "$repo/lean/Yulang/I137C663NormalString.lean")" = 5cd3d4d87dcf21d2b3102753a94a9709299991b4
test "$(git hash-object -- "$repo/lean/Yulang/I137C663Prefix.lean")" = 98fcc49b995e9b91e24efb68b57c36cc9982b6ff
echo 'PASS exact earlier prefix and normal-string modules'
timeout 740s bash "$d/replay-candidate-agreement.sh" "$repo" "$rust" "$lean" "$out/agreement" > "$out/prior.txt"
tail -1 "$out/prior.txt"
base="$out/agreement"
native="$base/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
prior="$base/original/held"
outobj="$out/objects"
mkdir -p "$outobj/Yulang"
cp "$prior/observation/extent/objects/Yulang/I137C662Observer.olean" "$outobj/Yulang/"
export LEAN_PATH="$outobj:$native:$base/original/window:$prior/shape/selection/rank/coords:$prior/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in I137C661Prefix I137C663NormalString I137C663Prefix; do
 timeout 75s "$lean" "${flags[@]}" --root="$repo/lean" -o "$outobj/Yulang/$m.olean" "$repo/lean/Yulang/$m.lean" > "$out/$m.txt"
done
timeout 45s "$lean" "${flags[@]}" --root="$d" -o "$outobj/IncomingScope667.olean" "$d/IncomingScope667.lean" | tee "$out/scope.txt"
timeout 45s "$lean" "${flags[@]}" --root="$d" --run "$d/IncomingScopeRuntime667.lean" "$old" "$quoted" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'scope.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==3
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C667 incoming scope PASS: three additional strict declarations and eight controls; no fresh Rust')
PY
