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
test "$(git hash-object -- "$rust/tests/string_literal_recovery.rs")" = fb7ab5e39ccedcf264e6f13c5bebe6b1567a2852
test "$(git hash-object -- "$rust/tests/literal.rs")" = 20d4b7009e85251688a7cea8c8ae401b7449e261
mkdir "$out/authored"
python3 - "$rust/tests/string_literal_recovery.rs" "$rust/tests/literal.rs" "$out/authored" <<'PY_FIX'
import re,json,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text().split("fn valid_unicode_and_escaped_physical_lines_do_not_publish_recovery()",1)[1].split("] {",1)[0]
pattern=r'"(?:[^"\\]|\\.)*"'
rows=[json.loads(x) for x in re.findall(pattern,s)]
assert len(rows)==6
out=Path(sys.argv[3])
for i,n in [(1,'unicode'),(2,'lambda'),(3,'lf'),(4,'crlf')]:
 (out/n).write_bytes(rows[i].encode())
q=Path(sys.argv[2]).read_text().split("fn escaped_quote_before_a_second_quote_is_string_content()",1)[1].split('let (green,',1)[0]
x=re.search(r'let source = ('+pattern+r');',q)
assert x and json.loads(x[1])=='"\\""'
(out/'double-quote').write_bytes(json.loads(x[1]).encode())
print('PASS five exact Rust-authored literals extracted from two pinned test blobs')
PY_FIX
timeout 380s bash "$here/replay-opaque-string.sh" "$repo" "$rust" "$lean" "$out/opaque" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/opaque/quote/prior/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/EscapeOwner667.olean" "$here/EscapeOwner667.lean" | tee "$out/edges.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/EscapeOwnerRuntime667.lean" "$out/authored" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'edges.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==8
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==10 and all(x.startswith('PASS ') for x in r)
print('C667 escape ownership PASS: eight additional strict declarations and ten controls; no fresh Rust')
PY
