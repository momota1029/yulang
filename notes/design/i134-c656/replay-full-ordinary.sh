#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN VERIFIED_ORDINARY_STAGE_OBJECTS OUTPUT"; exit 2; fi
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
stages=(
  OrdinaryData OrdinaryBytes OrdinaryTapeA OrdinaryTapeB OrdinaryClean OrdinarySpelling
  OrdinaryFrames OrdinaryLoader OrdinaryArgData OrdinaryArgReadTable OrdinaryArgument
  OrdinaryStatic OrdinaryNormalized OrdinaryPrelude
)
if [[ -f "$src/$d/OrdinaryElection.lean" ]]; then stages+=(OrdinaryElection); fi
if [[ -f "$src/$d/OrdinaryReady.lean" ]]; then stages+=(OrdinaryLiteral OrdinaryReady); fi
for f in "${stages[@]}"; do
  rm -f "$out/objects/$f.olean" "$out/objects/$f.olean.server" "$out/objects/$f.olean.private" "$out/objects/$f.ir"
  timeout 205s "$lean" --root="$src/$d" "${flags[@]}" -o "$out/objects/$f.olean" "$src/$d/$f.lean" > "$out/logs/$f.txt"
  echo "PASS strict $f"
done
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
d=Path(sys.argv[1])
names=['OrdinaryBytes','OrdinarySpelling','OrdinaryLoader','OrdinaryArgument','OrdinaryStatic','OrdinaryPrelude']
if (d/'OrdinaryElection.txt').exists(): names.append('OrdinaryElection')
if (d/'OrdinaryReady.txt').exists(): names += ['OrdinaryLiteral','OrdinaryReady']
text=''.join((d/(n+'.txt')).read_text() for n in names)
a=re.findall(r'depends on axioms: \[([^]]*)\]',text)
assert len(a)+text.count('does not depend on any axioms')==(20 if 'OrdinaryReady' in names else 17 if 'OrdinaryElection' in names else 15)
assert all({x.strip() for x in group.split(',')} <= {'propext','Classical.choice','Quot.sound'} for group in a)
print('PASS ordinary original-source kernel stages: '+', '.join(names))
PY
