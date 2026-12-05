#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN C655_OBJECTS OUTPUT"; exit 2; fi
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
m=Yulang/GeneralDeclarativeI65I74SurfaceA2I134RetainedStaging656
d=notes/design/i134-c656
rm -f "$out/objects/$m.olean" "$out/objects/$m.olean.server" "$out/objects/$m.olean.private" "$out/objects/$m.ir"
timeout 70s "$lean" --root="$src/lean" "${flags[@]}" -o "$out/objects/$m.olean" "$src/lean/$m.lean" > "$out/logs/module.txt"
timeout 70s "$lean" --root="$src/lean" "${flags[@]}" "$src/lean/Audit/I134C656.lean" > "$out/logs/axioms.txt"
timeout 85s "$lean" --root="$src/$d" "${flags[@]}" "$src/$d/ProducePacket.lean" > "$out/logs/producer.txt"
timeout 65s "$lean" --root="$src/$d" "${flags[@]}" --run "$src/$d/RetainedActual.lean" > "$out/logs/runtime.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
text=(p/'axioms.txt').read_text()+(p/'producer.txt').read_text()
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==6
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
assert sum(line.startswith('PASS ') for line in (p/'runtime.txt').read_text().splitlines())==5
print('PASS C656 staged retained release: one strict module, six audits, five raw-source controls')
PY
