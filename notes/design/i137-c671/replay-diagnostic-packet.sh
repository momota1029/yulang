#!/usr/bin/env bash
set -euo pipefail
# Checkout, exact yu-syntax src, Lean binary, empty output, all C650 fixtures, complete C651 archived sources.
[[ $# = 6 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
dest=$(realpath "$4")
test -z "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)"
fixtures=$(realpath "$5")
archived=$(realpath "$6")
here="$repo/notes/design/i137-c671"
prev="$repo/notes/design/i137-c670"
while read -r sha name; do
  test "$(git hash-object -- "$fixtures/$name")" = "$sha"
done < "$here/c650-fixtures.sha"
timeout 1100s bash "$prev/replay-binding-whitespace.sh" "$repo" "$rust" "$lean" "$dest/c670" "$fixtures" "$archived" > "$dest/c670.log"
tail -1 "$dest/c670.log"
out="$dest/c670"
source <(sed -n '/^a="\$out\/gap\//,/^export LEAN_PATH=/{ /^mkdir /d; p; }' "$prev/replay-binding-whitespace.sh")
mkdir -p "$dest/objects"
export LEAN_PATH="$dest/objects:$LEAN_PATH"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/DiagnosticPacket671.olean" "$here/DiagnosticPacket671.lean" | tee "$dest/axioms.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/DiagnosticPacketRuntime671.lean" "$fixtures" "$fixtures" | tee "$dest/runtime.txt"
python3 - "$dest" <<'PY'
import sys,re
from pathlib import Path
d=Path(sys.argv[1])
results=re.findall(r"^'(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'axioms.txt').read_text(),re.M)
assert len(results)==len({n for n,a in results})==4
assert all({x.strip() for x in s.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for n,s in results)
rows=(d/'runtime.txt').read_text().splitlines()
assert sum(r.startswith('PASS ') for r in rows)==23
assert sum(r.startswith('STATIC ') for r in rows)==10
print('C671 exact archived diagnostic packet PASS: 4 strict declarations and 23 controls; controlled parser only')
PY
