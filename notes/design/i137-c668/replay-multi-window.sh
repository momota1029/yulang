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
here="$repo/notes/design/i137-c668"
old="$repo/notes/design/i137-c661/fixtures"
quoted="$repo/notes/design/i137-c662/fixtures/quoted-punctuation.yu"
timeout 1100s bash "$here/replay-multi-literal.sh" "$repo" "$rust" "$lean" "$out/multi" > "$out/prior.txt"
tail -1 "$out/prior.txt"
a="$out/multi/head/source/auto/automatic/selected/scope"
b="$a/agreement"
native="$b/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$b/original/held"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/multi/objects:$a/objects:$out/multi/head/source/recovery/scope/objects:$native:$b/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/MultiWindow668.olean" "$here/MultiWindow668.lean"|tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/MultiWindowRuntime668.lean" "$quoted" "$old"|tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==7
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==11 and all(x.startswith('PASS ') for x in r)
print('C668 multi window PASS: seven strict declarations and eleven controls; no fresh Rust')
PY
