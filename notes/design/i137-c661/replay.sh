#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay.sh REPOSITORY LEAN_BINARY VERIFIED_C651_OBJECTS FRESH_OUT
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$base/." "$out/objects/"
export LEAN_PATH="$out/objects"
cd "$repo"
here="notes/design/i137-c661"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
echo "$version"
while read -r sha path; do
  test "$(git hash-object -- "$path")" = "$sha"
done < "$here/fixtures.sha"
echo 'PASS 14 exact frozen audit fixture blobs'
flags=(-j 1 --trust=0 -DwarningAsError=true)
for step in Prefix Terminal TokenLex Source Ordered Transport; do
  mod="Yulang/I137C661$step"
  timeout -k 5s 35s "$lean" "${flags[@]}" --root="$repo/lean" \
    -o "$out/objects/$mod.olean" "$repo/lean/$mod.lean" > "$out/logs/$step.txt" 2>&1
  echo "PASS focused strict $mod"
done
timeout -k 5s 35s "$lean" "${flags[@]}" --root="$repo/lean" \
  "$repo/lean/Audit/I137C661.lean" > "$out/logs/audit.txt" 2>&1
timeout -k 5s 45s "$lean" "${flags[@]}" --run "$repo/$here/Runtime661.lean" \
  "$repo/$here/fixtures" > "$out/logs/runtime.txt" 2>&1
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
root=Path(sys.argv[1])
allowed={"propext","Classical.choice","Quot.sound"}
text=(root/"audit.txt").read_text()
pat=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
rows=re.findall(pat,text,re.M)
assert len(rows)==14 and len({n for n,_ in rows})==14
assert all({x.strip() for x in a.split(",") if x.strip()}<=allowed for _,a in rows)
checks=(root/"runtime.txt").read_text().splitlines()
assert len([c for c in checks if c.startswith("PASS ")])==20
assert checks[-1]=="C661 scoped guard runtime PASS"
print("PASS 14 canonical audit declarations; only standard axioms")
print("PASS 20 exact original, contrast, or scope-runtime checks")
PY
cat "$out/logs/audit.txt" "$out/logs/runtime.txt"
