#!/usr/bin/env bash
# Each input is folded once. Only the aggregate table reaches the typesetter.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
bin="${YUAMI_BIN:-${YULANG_BIN:-yuami}}"
if [[ "$bin" != */* ]]; then bin="$(command -v "$bin")"; fi
if [[ "$bin" != /* ]]; then bin="$PWD/$bin"; fi
export YUAMI_CACHE=off YULANG_CACHE=off
umask 077
if (( $# == 0 )); then set -- "$here/a.txt" "$here/b.txt"; fi
work="$(mktemp -d "${TMPDIR:-/tmp}/yumark-latency.XXXXXXXX")"
work="$(cd "$work" && pwd -P)"
"$bin" run "$here/bins.yu" -- "$@" >"$work/bins.txt"
cp "$here/curve.yu" "$work/curve.yu"
cd "$work"
mkdir site
"$bin" run curve.yu -o site/index.pdf
"$bin" paper --strip-source --slider "41 ms" curve.yu site/index.html {0..100}" ms"
printf '%s\n' "$work/site"
