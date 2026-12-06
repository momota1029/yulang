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
here="$repo/notes/design/i137-c667"
quoted="$repo/notes/design/i137-c662/fixtures/quoted-punctuation.yu"
old="$repo/notes/design/i137-c661/fixtures"
timeout 830s bash "$here/replay-selected-literal.sh" "$repo" "$rust" "$lean" "$out/selected" > "$out/prior.txt"
tail -1 "$out/prior.txt"
base="$out/selected/scope/agreement"
native="$base/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$base/original/held"
obj="$out/selected/scope/objects"
export LEAN_PATH="$obj:$native:$base/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$obj/AutomaticMasks667.olean" "$here/AutomaticMasks667.lean" | tee "$out/auto.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/AutomaticMasksRuntime667.lean" "$quoted" "$old" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'auto.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==4
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C667 automatic masks PASS: four additional strict declarations and eight controls; no fresh Rust')
PY
