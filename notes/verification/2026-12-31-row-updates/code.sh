#!/usr/bin/env bash
# Optional Linux x86-64 code inspection, independent of elapsed time.
set -euo pipefail
export LC_ALL=C
name='::lanes::stateful::portable::run::<false, alloc::vec::Vec<[i64; 3]>>'
read -r start size _ < <(nm -S -C "$1" | grep -F "$name")
objdump -Mintel -d --start-address="0x$start" --stop-address="$((16#$start + 16#$size))" "$1" |
    awk -v bytes="$((16#$size))" '/cmp[[:space:]]+[^,]+,0x(3f|40|3fff|4000)$/ {n++}
        END {print "bytes", bytes, "selected_cmp", n+0}'
