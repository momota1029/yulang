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
audit="$repo/notes/design/supervisor-audit-2026-12-06-c651/README.md"
test "$(git hash-object -- "$audit")" = f45ae8419455104c2c0175be927c656d688cff89
grep -q '1192 と 1196' "$audit"
test "$(git hash-object -- "$repo/notes/design/i137-c661/fixtures/reserved-argument.yu")" = df8221768f7224c64d0ce48e920c5d765a2cf628
echo 'PASS exact historical audit and reserved-argument fixture; historical coordinates are supplied observations only'
timeout 810s bash "$here/replay-incoming-scope.sh" "$repo" "$rust" "$lean" "$out/scope" > "$out/prior.txt"
tail -1 "$out/prior.txt"
base="$out/scope/agreement"
native="$base/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$base/original/held"
obj="$out/scope/objects"
export LEAN_PATH="$obj:$native:$base/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$obj/RecoveryReject667.olean" "$here/RecoveryReject667.lean" | tee "$out/reject.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/RecoveryRejectRuntime667.lean" "$repo/notes/design/i137-c661/fixtures/reserved-argument.yu" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'reject.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==4
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C667 recovery rejection PASS: four additional strict declarations and eight controls; no fresh Rust')
PY
