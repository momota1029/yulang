#!/usr/bin/env bash
set -euo pipefail
# CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY VERIFIED_C662_CORE_OUTPUT EMPTY_OUTPUT
[[ $# == 5 ]]
repo=$(realpath "$1")
rust=$(realpath "$2")
lean=$(realpath "$3")
base=$(realpath "$4")
mkdir -p "$5"
out=$(realpath "$5")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c663"
old="$repo/notes/design/i137-c661/fixtures"
older="$repo/notes/design/i137-c662/fixtures"
mkdir "$out/objects" "$out/logs"
objects="$out/objects"
cp -as "$base/objects/." "$objects/"
test -f "$objects/Geometry662.olean"
test -f "$objects/Yulang/I137C661Prefix.olean"
export LEAN_PATH="$objects"
flags=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version | tee "$out/logs/toolchain.txt"
grep -qF 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/logs/toolchain.txt"
python3 "$here/verify-rust-slices.py" "$rust" | tee "$out/logs/rust-source.txt"
for module in Gap NormalString Prefix; do
  printf '%s\n' "Core Yulang.I137C663${module}"
  timeout 60s "$lean" "${flags[@]}" --root="$repo/lean" \
    -o "$objects/Yulang/I137C663${module}.olean" "$repo/lean/Yulang/I137C663${module}.lean"
done
timeout 60s "$lean" "${flags[@]}" --root="$repo/lean" "$repo/lean/Audit/I137C663.lean" \
  | tee "$out/logs/audit.txt"
timeout 70s "$lean" "${flags[@]}" --root="$here" -o "$objects/PrefixWindows663.olean" "$here/PrefixWindows663.lean" \
  | tee "$out/logs/windows.txt"
while read -r sha name; do
  test "$(git hash-object -- "$repo/$name")" = "$sha"
done < "$here/runtime-fixtures.sha"
timeout 80s "$lean" "${flags[@]}" --root="$here" --run "$here/Runtime663.lean" "$old" "$older" "$here/fixtures" \
  | tee "$out/logs/runtime.txt"
python3 - "$out/logs" <<'PY'
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
seen = {}
for log, n in [("audit", 29), ("windows", 4)]:
    contents = (root / (log+".txt")).read_text()
    found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", contents, re.M)
    assert len(found) == n, (log, len(found), n)
    for d, aa in found:
        assert d not in seen, d
        seen[d] = aa
        assert {a.strip() for a in aa.split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"}
runtime = (root / "runtime.txt").read_text().splitlines()
assert len(runtime) == 30 and sum(r.startswith("PASS ") for r in runtime) == 25, runtime
print("C663 focused PASS: 33 unique standard-axiom checks; 25 Lean runtime comparisons")
print("Rust source anchors verified; no executable Rust or full Lake build claimed")
PY
