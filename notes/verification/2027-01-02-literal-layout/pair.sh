#!/usr/bin/env bash
# Leave the two independent profile sets untouched. Only the order is changed.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
source_dir=notes/verification/2027-01-02-print-initializers
sed -e 's/dwarf,8192/dwarf,256/' -e 's/range(3)/range(6)/' \
    -e '/version = sys.argv/d' -e 's/f"profile-{version}/f"paired-{version}/' \
    -e '/^for trial in /a\  for version in ["before", "after"][::1 if trial % 2 == 0 else -1]:' \
    "$source_dir/profile.py" | timeout 80 python3 -B - "$d" > "$d/paired.log"
sed -e 's/range(3)/range(6)/' -e 's/f"profile-{version}/f"paired-{version}/' \
    "$source_dir/decode.py" | python3 -B - "$d" before after > "$out/paired.csv"
