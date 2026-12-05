#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN PHYSICAL_STAGE_OBJECTS OUTPUT"; exit 2; fi
src=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$base/." "$out/objects/"
cd "$src"
export LEAN_PATH="$out/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
v=$("$lean" --version)
[[ "$v" == *"4.35.0"* && "$v" == *eb6cafb7290e8bd5f2937522d8d804f58f02bafc* ]]
printf '%s\n' "$v"
m=Yulang/GeneralDeclarativeI65I74SurfaceA2I134Occurrence656
rm -f "$out/objects/$m.olean" "$out/objects/$m.olean.server" "$out/objects/$m.olean.private" "$out/objects/$m.ir"
timeout 80s "$lean" --root="$src/lean" "${flags[@]}" -o "$out/objects/$m.olean" "$src/lean/$m.lean" > "$out/logs/module.txt"
timeout 70s "$lean" --root="$src/lean" "${flags[@]}" "$src/lean/Audit/I134C656Occurrence.lean" > "$out/logs/axioms.txt"
python3 - "$out/logs/axioms.txt" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==5
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
print('PASS C656 occurrence: one strict module and five audits')
PY
