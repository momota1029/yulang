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
here="$repo/notes/design/i137-c664"
while read -r hash name; do test "$(git hash-object -- "$rust/$name")" = "$hash"; done < "$here/root-counter-inputs.sha"
printf '%s\n' 'PASS two exact pinned Rust file hashes'
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
timeout 45s "$lean" -j 1 --trust=0 -DwarningAsError=true --root="$here" "$here/RootCounters664.lean" | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
from pathlib import Path
import re,sys
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
assert len(a)==6 and len({n for n,_ in a})==6
assert all({v.strip() for v in deps.split(',') if v.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,deps in a)
print('C664 counters PASS: six strict local declarations; no Rust')
PY
