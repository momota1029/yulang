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
mkdir "$out/authored"
python3 - "$matrix" "$out/authored" <<'PY_MATRIX'
import json,re,sys
from pathlib import Path
src=Path(sys.argv[1]).read_text().split("fn public_line_doc_matrix_has_exact_direct_topology() {",1)[1].split("let inline = [",1)[0]
d=Path(sys.argv[2])
names=("empty-lf","empty-crlf","empty-eof","text-eof","text-lf","text-crlf")
for name in names:
    forms=re.findall(r'\("'+re.escape(name)+r'", ("(?:[^"\\]|\\.)*")\)',src)
    assert len(forms)==1,name
    (d/name).write_bytes(json.loads(forms[0]).encode())
print("PASS exact pinned Rust-authored input bytes extracted from six checked-in test literals")
PY_MATRIX
timeout 300s bash "$here/replay-native-doc.sh" "$repo" "$rust" "$lean" "$out/native" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/NativeLineExtent666.olean" "$here/NativeLineExtent666.lean" | tee "$out/extent.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/NativeLineRuntime666.lean" "$out/authored" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
d=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/'extent.txt').read_text(),re.M)
assert len(a)==len({k for k,v in a})==8
assert all({x.strip() for x in v.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for k,v in a)
r=(d/'runtime.txt').read_text().splitlines()
assert len(r)==12 and all(x.startswith('PASS ') for x in r)
print('C666 native line extent PASS: eight additional strict declarations and twelve comparisons; no fresh Rust')
PY
