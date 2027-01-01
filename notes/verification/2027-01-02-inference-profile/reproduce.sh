#!/usr/bin/env bash
# Linux x86_64, from the repository root. Supply a new directory for reports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?new report directory}")
test ! -e "$out"
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-hot-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=7 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export RUSTFLAGS="-Cforce-frame-pointers=yes" CFLAGS="-fno-omit-frame-pointer"
export CARGO_PROFILE_RELEASE_DEBUG=line-tables-only
unset YUAMI_STANDARD_HEADERS
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
ulimit -s 32768
mkdir "$P/src" "$P/bench" "$P/correct"
git archive 23683ca1a6fc4e05a469a3fdcb1fbb279ec26e22 | tar -xf - -C "$P/src"
cd "$P/src"
N=notes/verification
M=$N/2026-12-31-main-inference
python3 -B "$M/programs.py" "$P/inputs"
source "$N/2027-01-01-inference-cold/paths.sh"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/correct/"
cp "$here/sample.rs" "$P/bench/probe.rs"

build() {
    timeout 680 cargo build --release --locked -p yu-core --features syntax --lib
    python3 -B "$P/correct/compare.py" --link "$P/build/release" "$P/correct/$1"
    timeout 90 "$P/correct/$1" --check >"$P/$1.check"
    cmp "$P/plain.check" "$P/$1.check"
}
profile() {
    local args='"-Cforce-frame-pointers=yes", "-Cdebuginfo=line-tables-only",'
    if [[ -n ${2:-} ]]; then args="\"--cfg\", \"$2\", $args"; fi
    sed "s/\"-O\", Path/\"-O\", $args Path/" "$P/correct/compare.py" >"$P/bench/link.py"
    grep -q force-frame-pointers "$P/bench/link.py"
    python3 -B "$P/bench/link.py" --link "$P/build/release" "$P/bench/$1"
    time timeout 170 taskset -c "${CPU:-10}" "$P/bench/$1" "${files[@]}" \
        >"$P/$1.bin" 2>"$P/$1.base" || { cat "$P/$1.base" >&2; exit 1; }
    python3 -B "$here/stacks.py" "$P" "$1"
    rm -- "$P/bench/$1"
}
build plain
profile plain pilot
profile stack
python3 -B "$here/mark.py" "$P/src"
build marked
profile marked marked
rm -r -- "$P/build" "$P/bench" "$P/correct"
python3 -B "$here/read.py" "$P" "$out" "${files[@]}"
python3 -B "$here/fold.py" "$P" >"$out/calls.folded"
python3 -B "$here/chart.py" "$out/calls.folded" >"$out/profile.svg"
cat "$out/scopes.csv"
