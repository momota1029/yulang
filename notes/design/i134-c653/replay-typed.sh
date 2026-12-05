#!/usr/bin/env bash
set -euo pipefail
# First run replay.sh at base source commit 52685b6406e167e90e34c36e04c4e70ff6063039,
# then run this with the reread supplement tree and those verified objects.
if [[ $# != 4 ]]; then
  printf 'Usage: bash %s REPO LEAN_BINARY VERIFIED_C653_BASE_OBJECTS FRESH_OUTPUT\n' "$0"; exit 2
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
for name in Where Prelude Typed PreludeExact; do
  f="Yulang/GeneralDeclarativeI65I74SurfaceA2I134${name}653"
  timeout 150s "$lean" --root="$repo/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$repo/lean/$f.lean" >"$out/logs/$name.txt"
  printf 'PASS strict module %s\n' "$f"
done
f=Audit/I134C653Typed
timeout 150s "$lean" --root="$repo/lean" "${flags[@]}" -o "$out/objects/$f.olean" "$repo/lean/$f.lean" >"$out/logs/axioms.txt"
here=notes/design/i134-c653
for x in WhereRuntime PreludeRuntime; do
  timeout 120s "$lean" --root="$repo" "${flags[@]}" --run "$repo/$here/$x.lean" \
    "$repo/notes/design/i134-c652/fixtures" >"$out/logs/$x.txt"
done
timeout 200s "$lean" --root="$repo" "${flags[@]}" "$repo/$here/PlainSmall.lean" >"$out/logs/plain-small.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
logs=Path(sys.argv[1])
s=(logs/'axioms.txt').read_text()+(logs/'plain-small.txt').read_text()
assert not any(k in s for k in ['warning:','error:','sorryAx'])
items=re.findall(r'depends on axioms: \[([^\]]*)\]',s)
total=len(items)+s.count('does not depend on any axioms')
assert total==23, total
assert all(set(x.strip() for x in a.split(','))<={'propext','Classical.choice','Quot.sound'} for a in items)
print(f'PASS {total} standard-only axiom checks')
for log,n in [('WhereRuntime',6),('PreludeRuntime',8)]:
  count=sum(l.startswith('PASS ') for l in (logs/(log+'.txt')).read_text().splitlines())
  assert count==n, (log,count,n)
  print(f'PASS {log}: {n}')
PY
