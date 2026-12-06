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
here="$repo/notes/design/i137-c666"
matrix="$rust/tests/doc_comment_matrix.rs"
test "$(git hash-object -- "$matrix")" = 2d73ace8564a3acb84832300ad3629a7b44e8765
python3 - "$matrix" "$out/close-example.yu" <<'PY_MATRIX'
import json,re,sys
from pathlib import Path
src=Path(sys.argv[1]).read_text().split('assert_recoveries("close suffix remainder"',1)[0]
line=[x for x in src.splitlines() if x.strip().startswith('let source = ')]
match=re.fullmatch(r'\s*let source = ("(?:[^"\\]|\\.)*");',line[-1])
assert match is not None
data=json.loads(match[1]).encode()
assert data==b"---\nbody\n---  \r\nmy after = 1\n"
Path(sys.argv[2]).write_bytes(data)
PY_MATRIX
timeout 320s bash "$here/replay-native-line.sh" "$repo" "$rust" "$lean" "$out/line" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/line/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/BlockClose666.olean" "$here/BlockClose666.lean" | tee "$out/close.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/BlockCloseRuntime666.lean" "$out/close-example.yu" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'close.txt').read_text(),re.M)
assert len(a)==len({k for k,v in a})==8
assert all({x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for k,v in a)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==12 and all(x.startswith('PASS ') for x in r)
print('C666 block close PASS: eight additional strict declarations and twelve comparisons; no fresh Rust')
PY
