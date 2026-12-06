#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT C650_FIXTURE_DIR FROZEN_C651_CHECKOUT
[[ $# = 6 ]]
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
timeout 660s bash "$here/replay-scope.sh" "$repo" "$rust" "$lean" "$out/scope" "$fixtures" > "$out/prior.txt"
tail -1 "$out/prior.txt"
a="$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/auto/automatic/selected/scope"
b="$a/agreement"
native="$b/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$b/original/held"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/scope/objects:$out/scope/origin/objects:$out/scope/origin/product/objects:$out/scope/origin/product/full/objects:$out/scope/origin/product/full/binding/objects:$out/scope/origin/product/full/binding/submit/objects:$out/scope/origin/product/full/binding/submit/envelope/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/objects:$a/objects:$out/scope/origin/product/full/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/recovery/scope/objects:$native:$b/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
python3 "$here/project-static.py" "$6" > "$out/FrozenStatic670.lean"
cmp "$out/FrozenStatic670.lean" "$here/FrozenStatic670.lean"
echo "PASS literal frozen static dependency slices and old executable entrypoints"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in FrozenStatic670 FrozenBridge670; do
  timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/$m.olean" "$here/$m.lean"
done | tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/FrozenBridgeRuntime670.lean" "$fixtures" "$old" | tee "$out/runtime.txt"
python3 - "$out" <<'ENDPY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==8
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==14 and all(x.startswith('PASS ') for x in r)
print('C670 frozen static differential PASS: 8 strict declarations and 14 controls; native parser still controlled')
ENDPY
