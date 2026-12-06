#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay-operator-envelope.sh REPO LEAN_BINARY VERIFIED_C661_OBJECTS FRESH_OUTPUT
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
while read -r sha path; do test "$(git hash-object -- "$path")" = "$sha"; done < "$here/fixtures.sha"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$repo/$here")
timeout -k 5s 45s "$lean" "${flags[@]}" -o "$out/objects/OperatorEnvelope661.olean" \
  "$repo/$here/OperatorEnvelope661.lean" > "$out/logs/audit.txt" 2>&1
timeout -k 5s 45s "$lean" "${flags[@]}" --run "$repo/$here/OperatorBoundary661.lean" \
  "$repo/$here/fixtures" > "$out/logs/control.txt" 2>&1
# Reuse exactly the original outcome tests under the further scope guard.
sed -e 's/^import Yulang.I137C661Source$/import OperatorEnvelope661/' \
    -e 's/runPilot661/runScoped661/g' -e 's/checkPilot661/checkScoped661/g' \
    "$repo/$here/Runtime661.lean" > "$out/RuntimeUnderEnvelope661.lean"
timeout -k 5s 45s "$lean" -j 1 --trust=0 -DwarningAsError=true --run \
  "$out/RuntimeUnderEnvelope661.lean" "$repo/$here/fixtures" > "$out/logs/normal.txt" 2>&1
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re, sys
r=Path(sys.argv[1]); x=(r/"audit.txt").read_text()
p=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
z=re.findall(p,x,re.M)
assert len(z)==3 and len({n for n,_ in z})==3
assert all({s.strip() for s in a.split(",") if s.strip()} <= {"propext","Classical.choice","Quot.sound"} for _,a in z)
assert (r/"control.txt").read_text().count("PASS ")==2
assert (r/"normal.txt").read_text().count("PASS ")==20
print("PASS 3 strict operator-envelope declarations, two scope-boundary checks and 20 rerun controls")
PY
cat "$out/logs/"{audit,control,normal}.txt
