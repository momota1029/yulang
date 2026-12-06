#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY EMPTY_OUTPUT
[[ $# = 3 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c664"
obs="$repo/lean/Yulang/I137C662Observer.lean"
test "$(git hash-object -- "$obs")" = ee8b87269ce6301b47b267918ced469b84df31a6
test "$(head -1 "$obs")" = 'import Yulang.I137C662Seal'
mkdir -p "$out/source/Yulang" "$out/objects/Yulang"
# Scope-limited extract: leave every observer declaration byte unchanged.
{ printf 'import Std\n'; tail -n +2 "$obs"; } > "$out/source/Yulang/I137C662Observer.lean"
flags=(-j 1 --trust=0 -DwarningAsError=true)
export LEAN_PATH="$out/objects"
"$lean" --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
printf '%s\n' 'PASS original observer blob hash; compile verbatim body with only import replaced'
timeout 45s "$lean" "${flags[@]}" --root="$out/source" \
  -o "$out/objects/Yulang/I137C662Observer.olean" "$out/source/Yulang/I137C662Observer.lean"
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/IfMissing664.olean" "$here/IfMissing664.lean" > "$out/if-audit.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" "$here/RecoveryTransport664.lean" | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
from pathlib import Path
import re,sys
items=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
assert len(items)==8 and len({name for name,_ in items})==8
assert all({a.strip() for a in aa.split(',') if a.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,aa in items)
print('C664 recovery PASS: eight strict statements over original observer declarations; extracted replay, no Rust')
PY
