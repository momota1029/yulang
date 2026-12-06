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
timeout 710s bash "$here/replay-candidate-windows.sh" "$repo" "$rust" "$lean" "$out/windows" > "$out/windows.txt"
timeout 390s bash "$repo/notes/design/i137-c666/replay-original-window-guard.sh" "$repo" "$rust" "$lean" "$out/original" > "$out/original.txt"
tail -1 "$out/windows.txt"
tail -1 "$out/original.txt"
native="$out/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$out/original/held"
export LEAN_PATH="$native:$out/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$native/CandidateAgreement667.olean" "$here/CandidateAgreement667.lean" | tee "$out/agree.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/CandidateAgreementRuntime667.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'agree.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==4
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==10 and all(x.startswith('PASS ') for x in r)
print('C667 candidate agreement PASS: four additional strict declarations and ten controls; no fresh Rust')
PY
