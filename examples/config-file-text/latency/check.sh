#!/usr/bin/env bash
# Compare all thresholds with a direct count, then publish the same times
# in a different order under different names, including CRLF and an unterminated line.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
bin="${YUAMI_BIN:-${YULANG_BIN:-yuami}}"
if [[ "$bin" != */* ]]; then bin="$(command -v "$bin")"; fi
if [[ "$bin" != /* ]]; then bin="$PWD/$bin"; fi
export YULANG_BIN="$bin" YULANG_CACHE=off
scratch="$(mktemp -d "${TMPDIR:-/tmp}/yumark-check.XXXXXXXX")"
scratch="$(cd "$scratch" && pwd -P)"
trap 'if [[ "$scratch" == */yumark-check.???????? ]]; then find "$scratch" -depth -delete; fi' EXIT
export TMPDIR="$scratch"
times=(18 100 41 40 0 92 5 41 29 86 13 74 118 45 8 39 41 27 28 11)
for ((t=0; t<=100; t++)); do
    n=0
    total=0
    for ms in "${times[@]}"; do
        if ((ms >= t)); then
            n=$((n+1))
            total=$((total+ms))
        fi
    done
    printf '%d|%d|%d\n' "$t" "$n" "$total"
done >"$scratch/expected"

first="$(bash "$here/build.sh")"
cmp "$scratch/expected" "$first/../bins.txt"

hidden="$scratch/非公開の記録 01.log"
{
    printf '%s\n' 'GET /api/ took 21 ms' 'GET /api/more words took 5 ms' \
        'GET /api/x took -1 ms' 'GET /api/x took 1 ms extra' 'POST /api/x took 0 ms'
    printf 'GET /api/tab\tfield took 11 ms\n'
} >"$hidden"
if "$bin" run "$here/bins.yu" -- "$hidden" >"$scratch/invalid" 2>&1; then
    echo "Accepted a file with no valid rows" >&2
    exit 1
fi
grep -qF '集計できる GET' "$scratch/invalid"
for ((i=${#times[@]}-1; i>=0; i--)); do
    printf 'GET /api/非公開/v2/private-item-%d took %d ms' "$i" "${times[i]}"
    if ((i)); then printf '\r\n'; fi
done >>"$hidden"

second="$(bash "$here/build.sh" "$hidden")"
cmp "$scratch/expected" "$second/../bins.txt"
cmp "$first/index.html" "$second/index.html"
test -s "$first/index.pdf"
test -s "$second/index.pdf"
if grep -aEq 'private-item-|非公開|/api/|<script [^>]*src=|WebAssembly' "$second"/index.{html,pdf}; then
    echo "Unexpected source or runtime in output" >&2
    exit 1
fi

cd "$scratch"
cp "$here/curve.yu" curve.yu
sed 's/^42|6|515$/42|6|516/' expected >bins.txt
if "$bin" run curve.yu -o invalid.pdf >error 2>&1; then
    echo "Accepted an inconsistent table" >&2
    exit 1
fi
grep -qF '合計が一致しません' error
echo '101 thresholds, renamed inputs, rejected data and identical HTML verified'
