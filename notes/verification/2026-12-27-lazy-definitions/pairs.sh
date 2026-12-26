#!/usr/bin/env bash
# Run one ordered pair of release test binaries. Both wait on the same CPU.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=$1
series=$2
before=$3
after=$4
prefix=effect::nominal::syntax::script::rows::incremental::edit_tests::declarations
cc -std=c11 -O2 -fPIC -Wall -Wextra -Werror -shared "$here/rounds.c" -o "$out/rounds.so" -ldl
pipe=$(mktemp -d "$out/pipes-XXXXXX")
mkfifo "$pipe/a" "$pipe/b"
exec 7<>"$pipe/a" 8<>"$pipe/b"
rm "$pipe/a" "$pipe/b"
rmdir "$pipe"
unset FIRST
if (( series % 2 )); then
    left=before
    right=after
else
    left=after
    right=before
fi
for version in "$left" "$right"; do
    run="$out/bench-$series-$version"
    test ! -e "$run.log"
    exe=${!version}
    test -x "$exe"
    if [[ $version == "$left" ]]; then
        in=7
        send=8
        start=(FIRST=1)
    else
        in=8
        send=7
        start=()
    fi
    { time timeout 90 taskset -c 8 env "${start[@]}" LD_PRELOAD="$out/rounds.so" \
        "$exe" "${prefix}::paired_declaration_parse" --ignored --exact --nocapture \
        --test-threads=1 3>"$run.clocks" 4<&"$in" 5>&"$send" >"$run.log" 2>&1; } 2>"$run.wall" &
    if [[ $version == "$left" ]]; then a=$!; else b=$!; fi
done
wait "$a"
wait "$b"
for version in "$left" "$right"; do
    run="$out/bench-$series-$version"
    python3 "$here/../2026-12-26-incremental-edges/match.py" "$run.log" "$run.clocks" >"$run.matched"
done
python3 - "$out/bench-$series-$left" "$out/bench-$series-$right" <<'PY'
from pathlib import Path
import sys

def boundaries(prefix):
    stamps = [tuple(map(int, line.split())) for line in Path(prefix + ".clocks").read_text().splitlines()]
    rows = [line.split() for line in Path(prefix + ".matched").read_text().splitlines()]
    assert len(stamps) == 122 and len(rows) == 24
    spans = []
    i = 1
    for round_ in range(12):
        start = i
        for slot in range(2):
            row = rows[2 * round_ + slot]
            assert row[0] == ("first", "middle", "last")[round_ // 4]
            assert (int(row[1]), int(row[2])) == (round_ % 4, slot)
            for wall, cpu in zip(row[5:8], row[8:11], strict=True):
                if cpu == "-":
                    assert wall == "0"
                    continue
                a, b = stamps[i:i+2]
                assert a[0] == b[0] and (b[1]-a[1], b[2]-a[2]) == (int(wall), int(cpu))
                i += 2
        assert i - start == 10
        spans.append((stamps[start][1], stamps[i-1][1]))
    return spans

previous = 0
for pair in zip(*(boundaries(p) for p in sys.argv[1:]), strict=True):
    for start, end in pair:
        assert previous < start < end
        previous = end
print("verified 12 alternating rounds, 48 edits")
PY
