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
here="$repo/notes/design/i134-c670"
timeout 1110s bash "$here/replay-source-anchors.sh" "$repo" "$rust" "$lean" "$out/anchors" "$5" "$6" > "$out/prior.txt"
tail -1 "$out/prior.txt"
mkdir "$out/objects"
row="$out/anchors/body/row/counts/incremental/previous"
layers=$(find "$out/anchors/body/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$out/objects:$out/anchors/objects:$out/anchors/body/row/counts/incremental/objects:$out/anchors/body/objects:$out/anchors/body/combined:$layers:$row/objects:$row/maximum/objects:$row/maximum/anchor/objects:$row/maximum/anchor/prior/op/flow/objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/IncrementalAuthored670.olean" "$here/IncrementalAuthored670.lean" | tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/IncrementalAuthoredRuntime670.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==4
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==4 and all(x.startswith('PASS ') for x in r)
print('C670 incremental source-body binding PASS: 4 strict declarations and 4 controls; no I-134 freeze')
PY
