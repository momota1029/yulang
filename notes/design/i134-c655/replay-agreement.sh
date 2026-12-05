#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN C655_ANCHORS_VERIFIED_OBJECTS FRESH_OUTPUT"; exit 2; fi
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
m=Yulang/GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655
here=notes/design/i134-c655
rm -f "$out/objects/$m.olean" "$out/objects/$m.olean.server" "$out/objects/$m.olean.private" "$out/objects/$m.ir"
timeout 95s "$lean" --root="$src/lean" "${flags[@]}" -o "$out/objects/$m.olean" "$src/lean/$m.lean" > "$out/logs/module.txt"
timeout 90s "$lean" --root="$src/lean" "${flags[@]}" "$src/lean/Audit/I134C655DelayAgreement.lean" > "$out/logs/axioms.txt"
timeout 95s "$lean" --root="$src" "${flags[@]}" --run "$src/$here/AgreementRuntime.lean" "$src/$here/fixtures" > "$out/logs/runtime.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
x=(p/'axioms.txt').read_text()
a=re.findall(r'depends on axioms: \[([^]]*)\]',x)
assert len(a)+x.count('does not depend on any axioms')==3
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
assert sum(line.startswith('PASS ') for line in (p/'runtime.txt').read_text().splitlines())==4
print('PASS DelayAgreement: 3 standard-only axiom checks and 4 actual-source controls')
PY
