#!/usr/bin/env bash
set -euo pipefail
# Checkout, Lean 4.35.0 binary, already checked C671 packet replay output, empty output, pinned C650 fixtures.
[[ $# = 5 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
packet=$(realpath "$3")
mkdir -p "$4"
dest=$(realpath "$4")
test -z "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)"
fixtures=$(realpath "$5")
here="$repo/notes/design/i137-c671"
prev="$repo/notes/design/i137-c670"
out="$packet/c670"
test "$(tail -1 "$out/runtime.txt")" = 'PASS complete archived prediction table; these are not native observations'
test "$(tail -1 "$packet/runtime.txt")" = 'PASS 1-my-missing.yu with original default or no loaded directive produces no static fault'
source <(sed -n '/^a="\$out\/gap\//,/^export LEAN_PATH=/{ /^mkdir /d; p; }' "$prev/replay-binding-whitespace.sh")
mkdir "$dest/objects"
export LEAN_PATH="$dest/objects:$packet/objects:$LEAN_PATH"
while read -r sha fname; do test "$(git hash-object -- "$fixtures/$fname")" = "$sha"; done < "$here/c650-fixtures.sha"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/DiagnosticCompleteness671.olean" "$here/DiagnosticCompleteness671.lean" | tee "$dest/axioms.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/DiagnosticCompletenessRuntime671.lean" "$fixtures" "$repo/notes/design/i137-c661/fixtures" | tee "$dest/runtime.txt"
python3 - "$dest" <<'PY'
import sys,re
from pathlib import Path
d=Path(sys.argv[1])
results=re.findall(r"^'(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'axioms.txt').read_text(),re.M)
assert len(results)==len({n for n,a in results})==4
assert all({x.strip() for x in s.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for n,s in results)
rows=(d/'runtime.txt').read_text().splitlines()
assert len(rows)==5 and all(r.startswith('PASS ') for r in rows)
print('C671 nonempty static completeness slice PASS: 4 strict declarations and 5 controls; native obligation open')
PY
