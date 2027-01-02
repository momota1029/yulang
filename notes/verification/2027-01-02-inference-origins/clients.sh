#!/usr/bin/env bash
# Same declaration with different content, alias versus independent value,
# a removed suffix, and a return to the original input in the same Prelude.
set -euo pipefail
P=$1
dir=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$P/clients"
for client in shared fresh changed removed; do
    {
        echo 'use std::stats::methods::*'
        if [[ $client == removed ]]; then
            echo 'say 42'
        else
            if [[ $client == changed ]]; then echo 'my empty = [9,8]'; else echo 'my empty = [7,8]'; fi
            if [[ $client == fresh ]]; then echo 'my last = [7,8]'; else echo 'my last = empty'; fi
            echo 'say (empty,last)'
        fi
    } > "$P/clients/$client.yu"
done
files=("$P"/clients/{shared,fresh,changed,removed,shared}.yu)
export YU_ORIGIN=trace YU_BINDERS=extend YU_CUT=delta YU_CUT_LOG=1
for binary in base test; do
    for task in focus report; do
        file="$P/$binary.client.$task"
        timeout 120 "$P/bench/$binary" "--$task" "${files[@]}" >"$file" 2>"$file.events"
        cmp "$P/base.client.$task" "$file"
    done
done
test "$(grep -c 'yu Ok' "$P/base.client.focus")" = 5
test "$(grep -Ec 'yu script .* Ok' "$P/base.client.report")" = 5
python3 -B "$dir/clients.py" "$P"
