#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay-name-slots.sh REPO LEAN_BINARY VERIFIED_C661_OBJECTS FRESH_OUTPUT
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
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$repo/$here")
timeout -k 5s 38s "$lean" "${flags[@]}" -o "$out/objects/NameSlots661.olean" \
  "$repo/$here/NameSlots661.lean" > "$out/logs/audit.txt" 2>&1
timeout -k 5s 38s "$lean" "${flags[@]}" --run "$repo/$here/NameSlotRuntime661.lean" \
  "$repo/$here/fixtures" > "$out/logs/runtime.txt" 2>&1
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re, sys
r=Path(sys.argv[1]); x=(r/"audit.txt").read_text()
p=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
z=re.findall(p,x,re.M)
assert len(z)==3 and len({n for n,_ in z})==3
assert all({s.strip() for s in a.split(",") if s.strip()} <= {"propext","Classical.choice","Quot.sound"} for _,a in z)
assert (r/"runtime.txt").read_text().count("PASS ")==1
print("PASS 3 strict field-slot declarations and one real-source control")
PY
cat "$out/logs/"{audit,runtime}.txt
