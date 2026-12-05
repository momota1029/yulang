#!/usr/bin/env bash
set -eu
if [[ $# != 4 ]]; then echo "Usage: $0 SOURCE_ROOT LEAN C655_FIRST_VERIFIED_OBJECTS FRESH_OUTPUT"; exit 2; fi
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
here=notes/design/i134-c655
for m in UpperTokens UpperAttested DelaySyntax DelayRun DelayRoster DelayElection Stitched DelayDictionary Final; do
  f=Yulang/GeneralDeclarativeI65I74SurfaceA2I134${m}655
  timeout 100s "$lean" --root="$src/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$src/lean/$f.lean" > "$out/logs/$m.txt"
  echo "PASS strict $m"
done
timeout 100s "$lean" --root="$src/lean" "${flags[@]}" "$src/lean/Audit/I134C655Extended.lean" > "$out/logs/axioms.txt"
for r in TokenRuntime DelayRuntime; do
  timeout 95s "$lean" --root="$src" "${flags[@]}" --run "$src/$here/$r.lean" "$src/$here/fixtures" > "$out/logs/$r.txt"
done
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
d=Path(sys.argv[1])
text=(d/'axioms.txt').read_text()
assert 'error:' not in text and 'warning:' not in text and 'sorryAx' not in text
printed=re.findall(r'depends on axioms: \[([^]]*)\]',text)
zero=text.count('does not depend on any axioms')
assert len(printed)+zero==48,(len(printed),zero)
assert all({t.strip() for t in a.split(',')} <= {'propext','Classical.choice','Quot.sound'} for a in printed)
print('PASS 48 standard-only axiom checks')
for name,n in [('TokenRuntime',6),('DelayRuntime',13)]:
    ran=sum(s.startswith('PASS ') for s in (d/(name+'.txt')).read_text().splitlines())
    assert ran==n,(name,ran,n)
    print(f'PASS {name}: {ran} actual-source controls')
PY
