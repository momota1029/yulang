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
test "$(git hash-object -- "$rust/lexical/lexer.rs")" = 1b47f67fc2fe515f973713b83c4e476a0dc67d9a
test "$(git hash-object -- "$rust/lexical/trivia.rs")" = 5551806e918544158871304d4df61f709651fb3e
echo 'PASS fixed ordinary (non-fenced) Rust comment sources'
test "$(git hash-object -- "$old/unselectable.yu")" = 8ad415c503fc8cbd3e45c3335c8174d3d467229b
echo 'PASS exact original unselectable bytes'
test "$(git hash-object -- "$rust/expression/if_expr.rs")" = d47065b923168d91f040209afe10f591b6e7bc40
echo 'PASS fixed Rust if-arm and else-arm source'
test "$(git hash-object -- "$rust/full_parse.rs")" = e6573b9469b45c38c7d802d012520ec8bbf9c90b
test "$(git hash-object -- "$rust/syntax_environment.rs")" = 298957dcc696571ff1e45d3844cb483ac472713c
echo 'PASS fixed Rust retained parser identity and caller syntax fingerprint sources'
timeout 1520s bash "$here/replay-if-else-tape.sh" "$repo" "$rust" "$lean" "$out/ifelse" > "$out/prior.txt"
tail -1 "$out/prior.txt"
a="$out/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/auto/automatic/selected/scope"
b="$a/agreement"
native="$b/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$b/original/held"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/ifelse/objects:$out/ifelse/gate/objects:$out/ifelse/gate/bridge/objects:$out/ifelse/gate/bridge/planner/objects:$out/ifelse/gate/bridge/planner/tape/objects:$out/ifelse/gate/bridge/planner/tape/block/objects:$out/ifelse/gate/bridge/planner/tape/block/parent/objects:$out/ifelse/gate/bridge/planner/tape/block/parent/multi/objects:$a/objects:$out/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/recovery/scope/objects:$native:$b/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in BundleGate668 HeldCapture668; do
  timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/$m.olean" "$here/$m.lean"
done | tee "$out/audit.txt"
for m in BundleGateRuntime668 HeldCaptureRuntime668; do
  timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/$m.lean" "$quoted" "$old"
done | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==12
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==12 and all(x.startswith('PASS ') for x in r)
print('C668 held bundle PASS: twelve strict declarations and twelve controls; no fresh Rust')
PY
