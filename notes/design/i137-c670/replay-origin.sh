#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT C650_FIXTURE_DIR
[[ $# = 5 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c670"
old="$repo/notes/design/i137-c661/fixtures"
extra="$repo/notes/design/i137-c662/fixtures"
quoted="$repo/notes/design/i137-c662/fixtures/quoted-punctuation.yu"
fixtures=$(realpath "$5")
test "$(git hash-object -- "$fixtures/entry.yu")" = 3fc2aca88cc8d452756022d207b30f5c1dce0e70
test "$(git hash-object -- "$fixtures/winner.yu")" = 66dba0ac4065e5f034f506cb648f44e22a0f0379
test "$(git hash-object -- "$fixtures/1-my-extra.yu")" = 61a7490e8329d5363b600d4e438fa2b2dbc013b1
test "$(git hash-object -- "$fixtures/clean.yu")" = 395e8376e7a3c1f266fe4b3dd0e9cb81537ce7f0
echo 'PASS pinned independent C650 originals and clean variant'
timeout 530s bash "$here/replay-product.sh" "$repo" "$rust" "$lean" "$out/product" > "$out/prior.txt"
tail -1 "$out/prior.txt"
a="$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/auto/automatic/selected/scope"
b="$a/agreement"
native="$b/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$b/original/held"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/product/objects:$out/product/full/objects:$out/product/full/binding/objects:$out/product/full/binding/submit/objects:$out/product/full/binding/submit/envelope/objects:$out/product/full/binding/submit/envelope/arg/objects:$out/product/full/binding/submit/envelope/arg/pinned/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/objects:$a/objects:$out/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/recovery/scope/objects:$native:$b/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in OriginalSubmission670 StaticOrigin670; do
  timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/$m.olean" "$here/$m.lean"
done | tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/StaticOriginRuntime670.lean" "$fixtures" "$old" | tee "$out/runtime.txt"
python3 - "$out" <<'ENDPY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==10
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==10 and all(x.startswith('PASS ') for x in r)
print('C670 original submission and static-origin closure PASS: 10 strict declarations and 10 controls; no native conformance claim')
ENDPY
