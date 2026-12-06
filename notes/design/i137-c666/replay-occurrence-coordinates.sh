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
test "$(git hash-object -- "$rust/structural_diagnostic.rs")" = a125d90461f9b9e2f5b8227787bc75d234fc7649
echo 'PASS exact Rust source blob for ancestor cast, record counter and checked final coordinate'
export LEAN_PATH="$out"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/OccurrenceCoordinates666.olean" "$here/OccurrenceCoordinates666.lean" | tee "$out/coords.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/OccurrenceCoordinateRuntime666.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'coords.txt').read_text(),re.M)
assert len(a)==len({k for k,v in a})==9
assert all({x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for k,v in a)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C666 occurrence coordinates PASS: nine strict declarations and eight comparisons; no fresh Rust')
PY
