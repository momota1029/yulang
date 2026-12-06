#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay-rejects.sh REPO LEAN_BINARY VERIFIED_C661_OWNERSHIP_OBJECTS FRESH_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
old=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/objects" ]]
mkdir -p "$out/objects" "$out/logs"
cp -as "$old/." "$out/objects/"
rm -f "$out/objects"/LiteralPrefix661.olean*
export LEAN_PATH="$out/objects"
cd "$repo"
here="notes/design/i137-c661"
version=$("$lean" --version)
[[ "$version" == *"4.35.0"* && "$version" == *"eb6cafb7290e8bd5f2937522d8d804f58f02bafc"* ]]
echo "$version"
while read -r sha path; do test "$(git hash-object -- "$path")" = "$sha"; done < "$here/fixtures.sha"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$repo/$here")
for name in LiteralPrefix661 RejectedTerminal661 ExactRejects661; do
  timeout -k 5s 90s "$lean" "${flags[@]}" -o "$out/objects/$name.olean" "$repo/$here/$name.lean" > "$out/logs/$name.txt" 2>&1
  echo "PASS focused strict $name"
done
timeout -k 5s 45s "$lean" "${flags[@]}" --run "$repo/$here/ExactRejectsRuntime661.lean" \
  "$repo/$here/fixtures" > "$out/logs/runtime.txt" 2>&1
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
r=Path(sys.argv[1]); files=["LiteralPrefix661","RejectedTerminal661","ExactRejects661"]
x="".join((r/(m+".txt")).read_text() for m in files)
pat=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
z=re.findall(pat,x,re.M)
assert len(z)==11 and len({n for n,_ in z})==11
assert all({a.strip() for a in axioms.split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"} for _,axioms in z)
runtime=(r/"runtime.txt").read_text().splitlines()
assert len(runtime)==4 and all(x.startswith("PASS ") for x in runtime)
print("PASS 8 additional audited declarations and 3 repeated prerequisite declarations")
print("PASS 4 complete original byte / returned packet runtime checks")
PY
cat "$out/logs/"{LiteralPrefix661,RejectedTerminal661,ExactRejects661,runtime}.txt
