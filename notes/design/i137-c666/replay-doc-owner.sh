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
while read -r h p; do test "$(git hash-object -- "$rust/$p")" = "$h"; done < "$here/doc-source-pins.sha"
echo 'PASS three exact pinned Rust source blobs for the expression Item caller, policy, and document judge'
mkdir -p "$out/objects"
export LEAN_PATH="$out/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
for m in DashOwner666 DocJudge666 DocCompose666 DocExtent666; do
 timeout 45s "$lean" "${f[@]}" --root="$here" -o "$LEAN_PATH/$m.olean" "$here/$m.lean" | tee "$out/$m.txt"
done
for m in DocRuntime666 DocExtentRuntime666; do
 timeout 45s "$lean" "${f[@]}" --root="$here" --run "$here/$m.lean" | tee "$out/$m.txt"
done
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1]); seen=set()
for m,n in [('DashOwner666',9),('DocJudge666',6),('DocCompose666',3),('DocExtent666',5)]:
 a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/(m+'.txt')).read_text(),re.M)
 assert len(a)==n
 for k,v in a:
  assert k not in seen and {x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
  seen.add(k)
for m,n in [('DocRuntime666',8),('DocExtentRuntime666',6)]:
 a=(o/(m+'.txt')).read_text().splitlines()
 assert len(a)==n and all(x.startswith('PASS ') for x in a)
print('C666 doc-owner PASS: 23 strict declarations and 14 local controls; no fresh Rust or global scope extension')
PY
