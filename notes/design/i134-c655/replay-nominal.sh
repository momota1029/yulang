#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN C655_AGREEMENT_VERIFIED_OBJECTS OUTPUT_LOG_DIR"; exit 2; fi
src=$(realpath "$1")
lean=$(realpath "$2")
objects=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
cd "$src"
export LEAN_PATH="$objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
v=$("$lean" --version)
[[ "$v" == *"4.35.0"* && "$v" == *eb6cafb7290e8bd5f2937522d8d804f58f02bafc* ]]
printf '%s\n' "$v"
here=notes/design/i134-c655
timeout 185s "$lean" --root="$src" "${flags[@]}" "$here/SmallNominal.lean" > "$out/nominal.txt"
timeout 185s "$lean" --root="$src" "${flags[@]}" "$here/SmallNominalCollision.lean" > "$out/collision.txt"
python3 - "$out/nominal.txt" "$out/collision.txt" <<'PY'
from pathlib import Path
import re,sys
text=''.join(Path(x).read_text() for x in sys.argv[1:])
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==2
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
print('PASS original nominal upper and same-name collision: 2 standard-only axiom checks')
PY
