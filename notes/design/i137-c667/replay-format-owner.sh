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
test "$(git hash-object -- "$rust/tests/literal.rs")" = 20d4b7009e85251688a7cea8c8ae401b7449e261
python3 - "$rust/tests/literal.rs" "$out/authored.yu" <<'PY_FIX'
import re,json,sys
from pathlib import Path
r=Path(sys.argv[1]).read_text().split("fn interpolation_format_is_raw_through_quote_escape_close_newlines_and_utf8()",1)[1]
m=re.search(r'let source = ("(?:[^"\\]|\\.)*");',r)
assert m
Path(sys.argv[2]).write_bytes(json.loads(m[1]).encode())
print('PASS exact format fixture bytes extracted from pinned Rust test')
PY_FIX
timeout 500s bash "$here/replay-unicode-bytes.sh" "$repo" "$rust" "$lean" "$out/bytes" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/FormatOwner667.olean" "$here/FormatOwner667.lean" | tee "$out/format.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/FormatOwnerRuntime667.lean" "$out/authored.yu" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'format.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==10
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==8 and all(x.startswith('PASS ') for x in r)
print('C667 format ownership PASS: ten additional strict declarations and eight controls; no fresh Rust')
PY
