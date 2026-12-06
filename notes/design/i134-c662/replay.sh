#!/usr/bin/env bash
set -euo pipefail
# REPO LEAN_BINARY VERIFIED_C651_OBJECTS FRESH_DIRECTORY
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i134-c662"
export LEAN_PATH="$out/objects"
mkdir "$LEAN_PATH"
cp -as "$base/." "$LEAN_PATH/"
"$lean" --version | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
flags=(-j 1 --trust=0 -DwarningAsError=true)
while read -r hash path; do
  test "$(git hash-object -- "$repo/$path")" = "$hash"
  name=${path#lean/}
  compiled="$LEAN_PATH/${name%.lean}.olean"
  test ! -e "$compiled"
  timeout -k 6s 210s "$lean" "${flags[@]}" --root="$repo/lean" \
    -o "$compiled" "$repo/$path" > "$out/$(basename "$path").log" 2>&1
done < "$here/dependency-manifest.sha"
timeout -k 6s 95s "$lean" "${flags[@]}" --root="$here" "$here/OriginView662.lean" \
  2>&1 | tee "$out/OriginView662.log"
python3 - "$out/OriginView662.log" <<'PY'
from pathlib import Path
from sys import argv
import re
log=Path(argv[1]).read_text()
decls=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
assert len({d for d,a in decls})==len(decls)==5
for name, text in decls:
    deps={x.strip() for x in text.split(",") if x.strip()}
    assert deps <= {"propext","Classical.choice","Quot.sound"}, (name,deps)
print("PASS five conditional I-134 pre-freeze declarations, standard axioms")
PY
