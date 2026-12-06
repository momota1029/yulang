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
timeout 260s bash "$here/replay-doc-offset.sh" "$repo" "$rust" "$lean" "$out/offset" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in DocMarkerBytes666 NativeDocMarker666; do
 timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/$m.olean" "$here/$m.lean" | tee "$out/$m.txt"
done
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/NativeDocRuntime666.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1]); seen=set()
for m,n in [('DocMarkerBytes666',12),('NativeDocMarker666',3)]:
 a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/(m+'.txt')).read_text(),re.M)
 assert len(a)==n
 for k,v in a:
  assert k not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
  seen.add(k)
a=(p/'runtime.txt').read_text().splitlines()
assert len(a)==6 and all(x.startswith('PASS ') for x in a)
print('C666 native marker PASS: fifteen additional strict declarations and six comparisons; no fresh Rust')
PY
