#!/usr/bin/env bash
set -euo pipefail
# Published working checkout, Lean binary, previously checked C670 authored-body replay output, empty output.
[[ $# = 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
dest=$(realpath "$4")
test -z "$(find "$dest" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i134-c671"
test -s "$base/objects/AuthoredBody670.olean"
test -d "$base/combined"
row="$base/row/counts/incremental/previous/maximum/anchor/prior/op/flow/objects"
layers=$(find "$base/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
mkdir "$dest/objects"
export LEAN_PATH="$dest/objects:$base/objects:$base/combined:$layers:$row"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 70s "$lean" "${flags[@]}" --root="$here" -o "$dest/objects/DeclaredOperation671.olean" "$here/DeclaredOperation671.lean" | tee "$dest/axioms.txt"
timeout 70s "$lean" "${flags[@]}" --root="$here" --run "$here/DeclaredOperationRuntime671.lean" "$here" | tee "$dest/runtime.txt"
python3 - "$dest" <<'PY'
import sys,re
from pathlib import Path
d=Path(sys.argv[1]);text=(d/'axioms.txt').read_text()
results=re.findall(r"^'(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
assert len(results)==len({n for n,a in results})==6
assert all({x.strip() for x in s.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for n,s in results)
rows=(d/'runtime.txt').read_text().splitlines()
assert len(rows)==8 and all(r.startswith('PASS ') for r in rows)
print('C671 canonical original declaration and body identity PASS: 6 strict declarations and 8 controls; I-134 not frozen')
PY
