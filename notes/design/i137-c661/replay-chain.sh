#!/usr/bin/env bash
set -euo pipefail
# Usage: bash replay-chain.sh REPO LEAN_BINARY VERIFIED_C651_OBJECTS FRESH_OUTPUT
# This rebuilds only the C661 focused graph and staging audits, not full Lake.
[[ $# == 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
base=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
[[ ! -e "$out/core" ]]
dir="$repo/notes/design/i137-c661"
fixtures="$dir/fixtures"
bash "$dir/replay.sh" "$repo" "$lean" "$base" "$out/core"
bash "$dir/replay-literals.sh" "$repo" "$lean" "$out/core/objects" "$out/literal"
bash "$dir/replay-ownership.sh" "$repo" "$lean" "$out/literal/objects" "$out/owner"
bash "$dir/replay-rejects.sh" "$repo" "$lean" "$out/owner/objects" "$out/rejects"
bash "$dir/replay-operator-envelope.sh" "$repo" "$lean" "$out/core/objects" "$out/operators"
bash "$dir/replay-name-slots.sh" "$repo" "$lean" "$out/core/objects" "$out/names"
flags=(-j 1 --trust=0 -DwarningAsError=true --root="$dir")
cd "$repo"
export LEAN_PATH="$out/owner/objects"
timeout -k 5s 40s "$lean" "${flags[@]}" "$dir/AddressUnique661.lean" > "$out/addresses.txt" 2>&1
export LEAN_PATH="$out/rejects/objects"
timeout -k 5s 40s "$lean" "${flags[@]}" --run "$dir/QuoteControl661.lean" > "$out/quote.txt" 2>&1
python3 - "$out" <<'PY'
from pathlib import Path
import re,sys
r=Path(sys.argv[1])
logs=[r/p/"logs"/f for p,fs in (
 ("core", ["audit.txt"]),
 ("literal", [s+"661.txt" for s in ["Join","LiteralPrefix","LiteralTokens","Reframe","Contrast","Literal","Duplicate"]]),
 ("owner", [s+"661.txt" for s in ["Ownership","ByteSpans","ExampleWindows","TerminalSeam"]]),
 ("rejects", ["LiteralPrefix661.txt","RejectedTerminal661.txt","ExactRejects661.txt"]),
 ("operators", ["audit.txt"]), ("names", ["audit.txt"])) for f in fs]
logs.append(r/"addresses.txt")
pat=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
bag={}
for file in logs:
    for name, axioms in re.findall(pat,file.read_text(),re.M):
        allowed={a.strip() for a in axioms.split(",") if a.strip()}
        assert allowed <= {"propext","Classical.choice","Quot.sound"}, (name,allowed)
        assert name not in bag or bag[name]==allowed
        bag[name]=allowed
assert len(bag)==52, len(bag)
assert (r/"quote.txt").read_text().startswith("PASS ")
print("PASS end-to-end focused C661 readback: 52 distinct audited declarations, all standard axioms")
PY
cat "$out/addresses.txt" "$out/quote.txt"
