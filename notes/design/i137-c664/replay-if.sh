#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT
[[ $# = 4 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c664"
fixtures="$repo/notes/design/i137-c661/fixtures"
export LEAN_PATH="$out"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
while read -r hash path; do
  case "$path" in
    fixtures/reserved-argument.yu) file="$fixtures/reserved-argument.yu" ;;
    *) file="$rust/$path" ;;
  esac
  test "$(git hash-object -- "$file")" = "$hash"
done < "$here/if-missing-inputs.sha"
printf '%s\n' 'PASS six pinned Rust source blobs and one original raw fixture'
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$out/IfMissing664.olean" "$here/IfMissing664.lean" | tee "$out/audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/IfMissingRuntime664.lean" "$fixtures/reserved-argument.yu" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
out=Path(sys.argv[1])
qs=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", (out/'audit.txt').read_text(), re.M)
assert len(qs)==7 and len({name for name, _ in qs})==7
assert all({a.strip() for a in aa.split(",") if a.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,aa in qs)
rt=(out/'runtime.txt').read_text().splitlines()
assert len(rt)==7 and all(a.startswith('PASS ') for a in rt)
print('C664 if-missing PASS: seven strict declarations, seven raw and local comparisons; no Rust executed')
PY
