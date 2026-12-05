#!/usr/bin/env bash
set -euo pipefail
# After replay.sh and replay-typed.sh, use the latter's verified objects.
if [[ $# != 4 ]]; then
  printf 'Usage: bash %s FINAL_SOURCE LEAN_BINARY VERIFIED_TYPED_OBJECTS FRESH_OUTPUT\n' "$0"; exit 2
fi
repo=$(realpath "$1")
lean=$(realpath "$2")
old=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$old/." "$out/objects/"
export LEAN_PATH="$out/objects"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
printf '%s\n' "$version"
cd "$repo"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for name in Strict OriginalWhereTransport; do
  f=Yulang/GeneralDeclarativeI65I74SurfaceA2I134${name}653
  timeout 120s "$lean" --root="$repo/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$repo/lean/$f.lean" >"$out/logs/$name.txt"
  printf 'PASS strict module %s\n' "$f"
done
for name in Strict WhereTransport; do
  f=Audit/I134C653${name}
  timeout 120s "$lean" --root="$repo/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$repo/lean/$f.lean" >"$out/logs/axioms-$name.txt"
done
timeout 90s "$lean" --root="$repo" "${flags[@]}" --run \
  "$repo/notes/design/i134-c653/StrictRuntime.lean" "$repo/notes/design/i134-c652/fixtures" >"$out/logs/runtime.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
logs=Path(sys.argv[1]); paths=list(logs.glob('axioms-*.txt'))
s='\n'.join(p.read_text() for p in paths)
assert not any(k in s for k in ['warning:','error:','sorryAx'])
items=re.findall(r'depends on axioms: \[([^\]]*)\]',s)
total=len(items)+s.count('does not depend on any axioms')
assert total==7, total
assert all(set(x.strip() for x in a.split(','))<={'propext','Classical.choice','Quot.sound'} for a in items)
assert sum(l.startswith('PASS ') for l in (logs/'runtime.txt').read_text().splitlines())==2
print('PASS 7 standard-only axiom checks and 2 original covariance mutation controls')
PY
