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
timeout 990s bash "$repo/notes/design/i137-c670/replay-coordinate-fit.sh" "$repo" "$rust" "$lean" "$out/fit" "$5" "$6" > "$out/prior.txt"
timeout 700s bash "$repo/notes/design/i134-c669/replay-anchor-replace.sh" "$repo" "$rust" "$lean" "$out/row" > "$out/prior-row.txt"
tail -1 "$out/prior.txt"
tail -1 "$out/prior-row.txt"
mkdir -p "$out/objects" "$out/combined/Yulang"
row="$out/row/counts/incremental/previous/maximum/anchor/prior/op/flow/objects"
find "$out/fit" -path '*/Yulang/*.olean' -type f | sort | while read -r f; do
  name=$(basename "$f")
  [[ -e "$out/combined/Yulang/$name" ]] || ln -s "$f" "$out/combined/Yulang/$name"
done
find "$row/Yulang" -name '*.olean' -type f | sort | while read -r f; do
  name=$(basename "$f")
  [[ -e "$out/combined/Yulang/$name" ]] || ln -s "$f" "$out/combined/Yulang/$name"
done
layers=$(find "$out/fit" -type f -name '*.olean' -printf '%h\n' | sort -u | paste -sd:)
export LEAN_PATH="$out/objects:$out/combined:$layers:$row"
flags=(-j 1 --trust=0 -DwarningAsError=true)
timeout 60s "$lean" "${flags[@]}" --root="$here" -o "$out/objects/AuthoredBody670.olean" "$here/AuthoredBody670.lean" | tee "$out/audit.txt"
timeout 60s "$lean" "${flags[@]}" --root="$here" --run "$here/AuthoredBodyRuntime670.lean" | tee "$out/runtime.txt"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
o=Path(sys.argv[1])
a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(o/'audit.txt').read_text(),re.M)
assert len(a)==len({p for p,q in a})==9
assert all({x.strip() for x in q.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for p,q in a)
r=(o/'runtime.txt').read_text().splitlines()
assert len(r)==6 and all(x.startswith('PASS ') for x in r)
print('C670 original body operation identity PASS: 9 strict declarations and 6 controls; I-134 not frozen')
PY
