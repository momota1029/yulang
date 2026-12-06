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
timeout 180s bash "$here/replay-doc-owner.sh" "$repo" "$rust" "$lean" "$out/doc" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/doc/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
for m in Utf8Doc666 RustOffset666; do
 timeout 45s "$lean" "${f[@]}" --root="$here" -o "$LEAN_PATH/$m.olean" "$here/$m.lean" | tee "$out/$m.txt"
done
timeout 45s "$lean" "${f[@]}" --root="$here" --run "$here/OffsetRuntime666.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1]); seen=set()
for m,n in [('Utf8Doc666',6),('RustOffset666',10)]:
 a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/(m+'.txt')).read_text(),re.M)
 assert len(a)==n
 for k,v in a:
  assert k not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
  seen.add(k)
a=(p/'runtime.txt').read_text().splitlines()
assert len(a)==6 and all(s.startswith('PASS ') for s in a)
print('C666 UTF-8 doc offset PASS: sixteen additional strict declarations and six controls; no fresh Rust')
PY
