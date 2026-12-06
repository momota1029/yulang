#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay-literals.sh REPO LEAN_BINARY VERIFIED_C661_OBJECTS FRESH_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
obj=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$obj/." "$out/objects/"
export LEAN_PATH="$out/objects"
cd "$repo"
here="notes/design/i137-c661"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
echo "$version"
while read -r sha path; do test "$(git hash-object -- "$path")" = "$sha"; done < "$here/fixtures.sha"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$repo/$here")
for name in Join661 LiteralPrefix661 LiteralTokens661 Reframe661 Contrast661 Literal661 Duplicate661; do
  timeout -k 5s 75s "$lean" "${flags[@]}" -o "$out/objects/$name.olean" "$repo/$here/$name.lean" > "$out/logs/$name.txt" 2>&1
  echo "PASS focused strict $name"
done
timeout -k 5s 45s "$lean" "${flags[@]}" --run "$repo/$here/LiteralRuntime661.lean" \
  "$repo/$here/fixtures" > "$out/logs/runtime.txt" 2>&1
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
r=Path(sys.argv[1])
text="".join(x.read_text() for x in sorted(r.glob("*661.txt")))
pattern=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
items=re.findall(pattern,text,re.M)
allowed={"propext","Classical.choice","Quot.sound"}
assert len(items)==12 and len({n for n,_ in items})==12
assert all({x.strip() for x in a.split(",") if x.strip()}<=allowed for _,a in items)
runtime=(r/"runtime.txt").read_text().splitlines()
assert len(runtime)==4 and all(c.startswith("PASS ") for c in runtime)
print("PASS 12 supplemental declarations; only standard axioms")
print("PASS 4 exact byte/ordered-packet runtime checks")
PY
for n in Join661 LiteralPrefix661 LiteralTokens661 Reframe661 Contrast661 Literal661 Duplicate661 runtime; do
  cat "$out/logs/$n.txt"
done
