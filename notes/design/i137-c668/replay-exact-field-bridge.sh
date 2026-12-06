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
extra="$repo/notes/design/i137-c662/fixtures"
test "$(git hash-object -- "$extra/field-if.yu")" = 4e1b995477060e89421583ec5fa4071466a90885
test "$(git hash-object -- "$extra/field-if-with-reserved-argument.yu")" = 7e76a341cecdcf73971168074427e5c03d4ced9f
test "$(git hash-object -- "$rust/expression/tails/fixed_access.rs")" = 07756ce97231e4122ebfdb18b267904466b3972e
echo 'PASS exact fixed-field Rust source and paired contextual original fixtures'
timeout 1760s bash "$here/replay-fixed-field.sh" "$repo" "$rust" "$lean" "$out/field" > "$out/prior.txt"
tail -1 "$out/prior.txt"
a="$out/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/auto/automatic/selected/scope"
b="$a/agreement"
native="$b/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$b/original/held"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/field/objects:$out/field/coarse/objects:$out/field/coarse/source/objects:$out/field/coarse/source/held/objects:$out/field/coarse/source/held/ifelse/objects:$out/field/coarse/source/held/ifelse/gate/objects:$out/field/coarse/source/held/ifelse/gate/bridge/objects:$out/field/coarse/source/held/ifelse/gate/bridge/planner/objects:$out/field/coarse/source/held/ifelse/gate/bridge/planner/tape/objects:$out/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/objects:$out/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/objects:$out/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/objects:$a/objects:$out/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/recovery/scope/objects:$native:$b/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/ExactFieldBridge668.olean" "$here/ExactFieldBridge668.lean"|tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/ExactFieldBridgeRuntime668.lean" "$extra" "$old"|tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==4
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==6 and all(x.startswith('PASS ') for x in r)
print('C668 exact field bridge PASS: four strict declarations and six controls; supplied same-parse still required; no fresh Rust')
PY
