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
here="$repo/notes/design/i137-c667"
test "$(git hash-object -- "$rust/literal/mod.rs")" = f7d4229330978a365bd67c4ed07a35cf8f4b2e75
test "$(git hash-object -- "$rust/lexical/opaque_region.rs")" = b925ab22a3e5882edb258af9eefc6e974d0d4025
echo 'PASS exact pinned source files for ordinary literal and recovery quote-width decisions'
timeout 320s bash "$repo/notes/design/i137-c666/replay-native-line.sh" "$repo" "$rust" "$lean" "$out/prior" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/prior/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/QuoteWidth667.olean" "$here/QuoteWidth667.lean" | tee "$out/theorems.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/QuoteWidthRuntime667.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'theorems.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==8
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C667 quote width PASS: eight additional strict declarations and eight model controls; no fresh Rust')
PY
