#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT LEAN_BINARY EMPTY_OUTPUT
[[ $# = 3 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c666"
fixture="$repo/notes/design/i137-c661/fixtures"
test "$(git hash-object -- "$repo/notes/design/i137-c662/parser-comparator/Owner662.rs")" = 7d74a3f585fc2dad77c406112c09ee5c3f18075a
test "$(git hash-object -- "$fixture/reserved-argument.yu")" = df8221768f7224c64d0ce48e920c5d765a2cf628
test "$(git hash-object -- "$fixture/open-block-comment.yu")" = 39460690288ee380784fb97a0cc7144bab516e0d
test "$(git hash-object -- "$fixture/extra-space.yu")" = f535dc8a85231a6f24b6f042bbd6b2e2609ace90
echo 'PASS exact existing Rust observer and three exact existing raw fixture blobs'
export LEAN_PATH="$out"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/TerminalWindow666.olean" "$here/TerminalWindow666.lean" | tee "$out/window.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/TerminalWindowRuntime666.lean" "$fixture" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'window.txt').read_text(),re.M)
assert len(a)==len({k for k,v in a})==4
assert all({x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for k,v in a)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C666 terminal window PASS: four additional strict declarations and eight comparisons; no fresh Rust')
PY
