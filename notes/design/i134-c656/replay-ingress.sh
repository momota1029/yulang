#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN OCCURRENCE_STAGE_OBJECTS OUTPUT"; exit 2; fi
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
d=notes/design/i134-c656
rm -f "$out/objects/IngressBase.olean" "$out/objects/IngressBase.olean.server" "$out/objects/IngressBase.olean.private" "$out/objects/IngressBase.ir"
timeout 90s "$lean" --root="$src/$d" "${flags[@]}" -o "$out/objects/IngressBase.olean" "$src/$d/IngressBase.lean" > "$out/logs/base.txt"
for x in Effect Pure Private; do
  timeout 230s "$lean" --root="$src/$d" "${flags[@]}" "$src/$d/Ingress$x.lean" > "$out/logs/$x.txt"
  echo "PASS strict ingress $x"
done
timeout 70s "$lean" --root="$src/$d" "${flags[@]}" --run "$src/$d/OrdinaryActual.lean" > "$out/logs/ordinary-run.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
text=''.join((p/n).read_text() for n in ('Effect.txt','Pure.txt','Private.txt'))
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==3
assert all({t.strip() for t in row.split(',')} <= {'propext','Classical.choice','Quot.sound'} for row in a)
assert sum(x.startswith('PASS ') for x in (p/'ordinary-run.txt').read_text().splitlines())==5
print('PASS original ordinary ingress: three standard-only audits and five full raw-source runtime controls')
PY
