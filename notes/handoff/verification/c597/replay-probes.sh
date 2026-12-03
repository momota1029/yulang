#!/usr/bin/env bash
# Args: built Rust probe, exact C596 verification directory, Lean binary,
#       published FrameData597.lean. LEAN_PATH must point to strict focused build.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")"; pwd)
probe=$(realpath "$1")
parent=$(realpath "$2")
lean=$(realpath "$3")
data=$(realpath "$4")
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir -p "$dir/fixtures"
cp "$parent"/fixtures/*.yu "$parent"/stress/shadow/quoted-shadow.yu "$here"/new-fixtures/*.yu "$dir/fixtures/"
python3 "$here/stress/generate_stress.py" "$dir/stress"
set -- "$dir"/fixtures/*.yu "$dir"/stress/*.yu
"$probe" "$@" > "$dir/rust.tsv" 2> "$dir/rust-raw.log"
python3 "$here/generate_actual.py" "$dir/fixtures/extra-impl-copy-with-prefix.yu" "$dir/rust.tsv" "$dir/rust-raw.log" > "$dir/FrameData597.lean"
cmp "$dir/FrameData597.lean" "$data"
cp "$here/RunFrames.lean.txt" "$dir/RunFrames.lean"
"$lean" -j 1 --trust=0 -DwarningAsError=true --run "$dir/RunFrames.lean" "$@" > "$dir/lean.tsv" 2> "$dir/mutations.txt"
python3 "$here/compare_frames.py" "$dir/rust.tsv" "$dir/lean.tsv" "$dir/rust-raw.log" "$@" > "$dir/compare.txt"
cmp "$dir/compare.txt" "$here/comparison.txt"
cmp "$dir/mutations.txt" "$here/mutations.txt"
python3 "$here/pack_observations.py" "$dir/rust.tsv" "$dir/rust-raw.log" "$@" > "$dir/observed.json"
cp "$here/RunCstFrames.lean.txt" "$dir/RunCstFrames.lean"
"$lean" -j 1 --trust=0 -DwarningAsError=true --run "$dir/RunCstFrames.lean" "$dir/observed.json" "$@" > "$dir/combined.txt"
cmp "$dir/combined.txt" "$here/combined.txt"
cat "$dir/compare.txt" "$dir/mutations.txt" "$dir/combined.txt"
"$probe" "$here/layout-controls/triple-lf.yu" > "$dir/layout.tsv" 2> "$dir/layout.txt"
cmp "$dir/layout.txt" "$here/layout-controls/rust.txt"
cat "$dir/layout.txt"
