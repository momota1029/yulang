#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY VERIFIED_C663_I134_OUTPUT VERIFIED_C662_I134_OBJECTS
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
new=$(realpath "$3")
old=$(realpath "$4")
here="$repo/notes/design/i134-c663"
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
while read -r sha file; do
  test "$(git hash-object -- "$repo/$file")" = "$sha"
done < "$here/skipped-source.sha"
python3 - "$here/fixtures" <<'PY'
from pathlib import Path
from sys import argv
r=Path(argv[1])
original=(r/"before.yu").read_bytes()
marker=b"role V 'x 'y:\n"
new=b"role Spare 'x 'y:\n    our x.spare: 'y -> str\n\n"
assert len(new)==46 and original.count(marker)==1
assert (r/"skipped-role.yu").read_bytes()==original.replace(marker,new+marker)
print("PASS exact 46-byte insertion and unchanged original child")
PY
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_PATH="$out:$new:$old"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$here")
timeout 60s "$lean" "${flags[@]}" -o "$out/AllocationLaw663.olean" "$here/AllocationLaw663.lean" > "$out/reused.txt"
timeout 60s "$lean" "${flags[@]}" "$here/SkippedRole663.lean" | tee "$out/skipped.txt"
grep -Fq "count_exactly_controls_id' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/skipped.txt"
grep -q '^PASS same retained source and id 28' "$out/skipped.txt"
