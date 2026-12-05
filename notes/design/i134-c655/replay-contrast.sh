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
timeout 110s "$lean" --root="$src" "${flags[@]}" "$here/CovarianceWitness.lean" > "$out/row-proof.txt"
timeout 150s "$lean" --root="$src" "${flags[@]}" "$here/SmallPureField.lean" > "$out/kernel-proof.txt"
timeout 110s "$lean" --root="$src" "${flags[@]}" --run "$here/CovarianceRuntime.lean" "$here/fixtures" > "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
text=(p/'row-proof.txt').read_text()+(p/'kernel-proof.txt').read_text()
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==5
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
assert sum(line.startswith('PASS ') for line in (p/'runtime.txt').read_text().splitlines())==2
print('PASS row contrast: 5 standard-only axiom checks and 2 actual-source controls')
PY
