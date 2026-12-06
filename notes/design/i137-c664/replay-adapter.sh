#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY EMPTY_OUTPUT
[[ $# = 3 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c664"
test "$(git hash-object -- "$repo/notes/design/i137-c662/parser-comparator/Owner662.rs")" = '7d74a3f585fc2dad77c406112c09ee5c3f18075a'
printf '%s\n' 'PASS exact C662 Rust comparator source blob, not executed'
timeout 120s bash "$here/replay-compare.sh" "$repo" "$lean" "$out/base" > "$out/compare.txt"
tail -n 1 "$out/compare.txt"
export LEAN_PATH="$out/base/core/objects"
timeout 45s "$lean" -j 1 --trust=0 -DwarningAsError=true --root="$here" "$here/AdapterRanges664.lean" | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
from pathlib import Path
import re,sys
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
assert len(a)==5 and len({n for n,_ in a})==5
assert all({q.strip() for q in deps.split(',') if q.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,deps in a)
print('C664 adapter PASS: five strict scoped statements; no Rust')
PY
