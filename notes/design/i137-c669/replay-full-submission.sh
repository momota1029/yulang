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
here="$repo/notes/design/i137-c669"
old="$repo/notes/design/i137-c661/fixtures"
extra="$repo/notes/design/i137-c662/fixtures"
quoted="$repo/notes/design/i137-c662/fixtures/quoted-punctuation.yu"
timeout 2100s bash "$here/replay-binding-site.sh" "$repo" "$rust" "$lean" "$out/binding" > "$out/prior.txt"
tail -1 "$out/prior.txt"
a="$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/auto/automatic/selected/scope"
b="$a/agreement"
native="$b/windows/zones/single/open/run/step/format/bytes/body/escape/opaque/quote/prior/native/offset/doc/objects"
earlier="$b/original/held"
mkdir "$out/objects"
export LEAN_PATH="$out/objects:$out/binding/objects:$out/binding/submit/objects:$out/binding/submit/envelope/objects:$out/binding/submit/envelope/arg/objects:$out/binding/submit/envelope/arg/pinned/objects:$out/binding/submit/envelope/arg/pinned/field/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/objects:$a/objects:$out/binding/submit/envelope/arg/pinned/field/coarse/source/held/ifelse/gate/bridge/planner/tape/block/parent/multi/head/source/recovery/scope/objects:$native:$b/original/window:$earlier/shape/selection/rank/coords:$earlier/observation/extent/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
for m in FullSubmission669; do
  timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/$m.olean" "$here/$m.lean"
done | tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/FullSubmissionRuntime669.lean" "$old" "$extra" | tee "$out/runtime.txt"
python3 - "$out" <<'ENDPY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==6
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==10 and all(x.startswith('PASS ') for x in r)
print('C669 full call admission PASS: 6 strict declarations and 10 controls; no fresh Rust')
ENDPY
