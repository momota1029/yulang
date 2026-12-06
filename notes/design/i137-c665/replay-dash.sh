#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
old="$repo/notes/design/i137-c664"
here="$repo/notes/design/i137-c665"
while read -r h p; do
 case "$p" in
   checkout/*) f="$repo/${p#checkout/}" ;;
   pinned/*) f="$rust/${p#pinned/}" ;;
   *) exit 2 ;;
 esac
 test "$(git hash-object -- "$f")" = "$h"
done < "$here/dash-source-pins.sha"
echo 'PASS four pinned Rust source/test blobs and four exact Lean source blobs'
mkdir -p "$out/objects/Yulang"
export LEAN_PATH="$out/objects"
f=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
for m in I137C661Prefix I137C663NormalString I137C663Prefix; do
 timeout 55s "$lean" "${f[@]}" --root="$repo/lean" -o "$LEAN_PATH/Yulang/$m.olean" "$repo/lean/Yulang/$m.lean" > "$out/$m.txt"
done
timeout 55s "$lean" "${f[@]}" --root="$old" -o "$LEAN_PATH/OrdinaryLine664.olean" "$old/OrdinaryLine664.lean" > "$out/slash.txt"
timeout 55s "$lean" "${f[@]}" --root="$here" -o "$LEAN_PATH/DashMode665.olean" "$here/DashMode665.lean" | tee "$out/audit.txt"
timeout 55s "$lean" "${f[@]}" --root="$here" --run "$here/DashRuntime665.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/'audit.txt').read_text(),re.M)
assert len(a)==6 and len({x for x,_ in a})==6
assert all({q.strip() for q in ds.split(',') if q.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,ds in a)
r=(p/'runtime.txt').read_text().splitlines()
assert len(r)==6 and all(x.startswith('PASS ') for x in r)
print('C665 dash PASS: six strict statements and six scoped runtime controls; no fresh Rust')
PY
