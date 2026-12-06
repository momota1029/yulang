#!/usr/bin/env bash
set -euo pipefail
# bash replay.sh CHECKOUT LEAN_BINARY C661_CHAIN_OUTPUT FRESH_OUTPUT
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
prior=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c662"
old="$repo/notes/design/i137-c661/fixtures"
mkdir "$out/objects" "$out/logs"
objects="$out/objects"
cp -as "$prior/core/objects/." "$objects/"
for n in Ownership661 ByteSpans661 TerminalSeam661 Literal661 LiteralPrefix661 LiteralTokens661 Reframe661 Join661; do
  test -f "$prior/owner/objects/$n.olean"
  ln -s "$prior/owner/objects/$n.olean" "$objects/$n.olean"
done
test -f "$prior/operators/objects/OperatorEnvelope661.olean"
ln -s "$prior/operators/objects/OperatorEnvelope661.olean" "$objects/OperatorEnvelope661.olean"
export LEAN_PATH="$objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | tee "$out/logs/toolchain.txt"
grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/logs/toolchain.txt"
for module in Seal Scoped Observer; do
  printf '%s\n' "Core Yulang.I137C662${module}"
  timeout 60s "$lean" --root="$repo/lean" "${flags[@]}" \
    -o "$objects/Yulang/I137C662${module}.olean" "$repo/lean/Yulang/I137C662${module}.lean" \
    2>&1 | tee "$out/logs/$module.txt"
done
timeout 60s "$lean" --root="$repo/lean" "${flags[@]}" "$repo/lean/Audit/I137C662.lean" \
  2>&1 | tee "$out/logs/Audit.txt"
for module in Tape662 Predict662 Geometry662 Status662 Space662 Joint662 Original662; do
  printf '%s\n' "Supplement $module"
  timeout 90s "$lean" --root="$here" "${flags[@]}" \
    -o "$objects/$module.olean" "$here/$module.lean" 2>&1 | tee "$out/logs/$module.txt"
done
while read -r sha path; do
  test "$(git hash-object -- "$old/${path##*/}")" = "$sha"
done < "$here/parser-comparator/prior-fixtures.sha"
while read -r sha path; do
  test "$(git hash-object -- "$here/fixtures/$path")" = "$sha"
done < "$here/fixtures/fixtures.sha"
timeout 90s "$lean" --root="$here" "${flags[@]}" --run "$here/Runtime662.lean" "$old" "$here/fixtures" \
  2>&1 | tee "$out/logs/runtime.txt"
python3 - "$out/logs" <<'PY2'
from pathlib import Path
import re,sys
root=Path(sys.argv[1])
logs=["Audit","Tape662","Predict662","Geometry662","Status662","Space662","Joint662","Original662"]
regex=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
known={}
for name in logs:
    for decl, ax in re.findall(regex,(root/f"{name}.txt").read_text(),re.M):
        axs={a.strip() for a in ax.split(",") if a.strip()}
        assert axs <= {"propext","Classical.choice","Quot.sound"}, (decl,axs)
        assert decl not in known, decl
        known[decl]=axs
assert len(known)==39, len(known)
lines=(root/"runtime.txt").read_text().splitlines()
assert len(lines)==26 and all(line.startswith("PASS ") for line in lines), len(lines)
print("PASS 39 unique C662 declarations audited, only standard axioms")
print("PASS 26 labeled runtime comparisons, including the 27-case spacing grid")
PY2
printf '%s\n' 'C662 focused replay PASS; no whole Lake/Rust claim'
