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
quoted="$repo/notes/design/i137-c662/fixtures/quoted-punctuation.yu"
old="$repo/notes/design/i137-c661/fixtures"
test "$(git hash-object -- "$old/extra-space.yu")" = f535dc8a85231a6f24b6f042bbd6b2e2609ace90
test "$(git hash-object -- "$old/reserved-argument.yu")" = df8221768f7224c64d0ce48e920c5d765a2cf628
test "$(git hash-object -- "$old/open-block-comment.yu")" = 39460690288ee380784fb97a0cc7144bab516e0d
timeout 700s bash "$here/replay-mask-set.sh" "$repo" "$rust" "$lean" "$out/zones" > "$out/prior.txt"
tail -1 "$out/prior.txt"
export LEAN_PATH="$out/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 45s "$lean" "${flags[@]}" --root="$here" -o "$LEAN_PATH/CandidateWindows667.olean" "$here/CandidateWindows667.lean" | tee "$out/windows.txt"
timeout 45s "$lean" "${flags[@]}" --root="$here" --run "$here/CandidateWindowsRuntime667.lean" "$quoted" "$old" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'windows.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==4
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==10 and all(x.startswith('PASS ') for x in r)
print('C667 candidate windows PASS: four additional strict declarations and ten controls; no fresh Rust')
PY
