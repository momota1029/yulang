#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY VERIFIED_C663_CORE_OUTPUT EMPTY_OUTPUT
[[ $# == 5 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
base=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c663"
old="$repo/notes/design/i137-c661/fixtures"
export LEAN_PATH="$out:$base/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$here")
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
while read -r sha name; do
  test "$(git hash-object -- "$rust/$name")" = "$sha"
done < "$here/table-pins.sha"
printf '%s\n' 'PASS 4 pinned Rust operator/header source blobs, no Rust binary invoked'
while read -r sha name; do
  test "$(git hash-object -- "$repo/$name")" = "$sha"
done < "$here/diagnostic-fixtures.sha"
timeout 60s "$lean" "${flags[@]}" -o "$out/PrefixExplain663.olean" "$here/PrefixExplain663.lean" >"$out/base-explain.log"
for m in PrefixLinear663 EffectiveTable663 SealedHeader663; do
  timeout 60s "$lean" "${flags[@]}" -o "$out/$m.olean" "$here/$m.lean" | tee "$out/$m.log"
done
timeout 90s "$lean" "${flags[@]}" --run "$here/PrefixLinearRuntime663.lean" "$old" "$here/fixtures" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
root=Path(sys.argv[1])
for module,n in [("PrefixLinear663",4),("EffectiveTable663",6),("SealedHeader663",4)]:
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                 (root/(module+".log")).read_text(),re.M)
    assert len(a)==n,a
    assert all({b.strip() for b in v.split(",") if b.strip()} <= {"propext","Classical.choice","Quot.sound"} for _,v in a)
lines=(root/"runtime.txt").read_text().splitlines()
assert len(lines)==16 and sum(x.startswith("PASS ") for x in lines)==8
print("C663 additional PASS: 14 scoped Lean declarations and 8 explanation replays")
PY
