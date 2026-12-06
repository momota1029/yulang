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
mkdir "$out/authored"
python3 - "$rust/tests/literal.rs" "$out/authored" <<'PY_FIX'
import re,json,sys
from pathlib import Path
raw=Path(sys.argv[1]).read_text()
lhs,rhs=raw.split('fn unicode_escape_valid_empty_and_malformed_end_have_exact_recovery()',1)[1].split('fn unicode_terminator_percent_and_eof_sentinels_remain_unconsumed()',1)
p=r'"(?:[^"\\]|\\.)*"'
a=[json.loads(x) for x in re.findall(r'^\s{12}('+p+r'),$',lhs,re.M)]
a=[x for x in a if x.startswith('"\\u{')]
b=[json.loads(x) for x in re.findall(r'^\s+source: ('+p+r'),$',rhs.split('\n#[test]',1)[0],re.M)]
assert len(a)==3 and len(b)==9,(len(a),len(b))
for k,v in zip('valid empty malformed q0 q1 p0 p1 qbad pbad e0 e1 ebad'.split(),a+b):
 (Path(sys.argv[2])/k).write_bytes(v.encode())
print('PASS twelve exact Rust-authored literal inputs extracted from the pinned source')
PY_FIX
timeout 440s bash "$here/replay-escape-owner.sh" "$repo" "$rust" "$lean" "$out/escape" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/escape/opaque/quote/prior/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/UnicodeEscape667.olean" "$here/UnicodeEscape667.lean" | tee "$out/body.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/UnicodeEscapeRuntime667.lean" "$out/authored" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'body.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==11
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==14 and all(x.startswith('PASS ') for x in r)
print('C667 Unicode escape PASS: eleven additional strict declarations and fourteen controls; no fresh Rust')
PY
