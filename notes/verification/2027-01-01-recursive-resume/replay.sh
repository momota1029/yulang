#!/usr/bin/env bash
# Run at the checkout root. Use a new output directory and two logical CPUs.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
unset YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/base-src" "$work/new-src"
base=5be672e4e4ac752a4673785507b02efa7c56da76
first=26e945b40df3fade8e83c3be3c2fa629b4fb16e9
second=8b768e6108ddd132c6d3d551db82efc408572d4a
third=9925765a1dcc7321258e1a78166163b9b6a3a736
stage=${4:-final}
case "$stage" in
    initial) implementation=$first ;;
    second) implementation=$second ;;
    final) implementation=$third ;;
    *) exit 2 ;;
esac
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$first~1" "$implementation" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
    git -C "$work/new-src" apply -
bash "$here/check.sh" "$work" prepare
for v in before after latest normal; do
    features=syntax,pdf
    if [[ $v == before || $v == latest ]]; then features+=,jit; fi
    src=$work/base-src
    if [[ $v == latest || $v == normal ]]; then src=$work/new-src; fi
    export CARGO_TARGET_DIR="$work/$v/target"
    (cd "$src" && cargo build --release --locked -j6 -p yu-core --features "$features" --lib --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$v/yuami"
    bash "$here/check.sh" "$work" "$v"
    if [[ $v == after || $v == normal ]]; then rm -r -- "$CARGO_TARGET_DIR"; fi
done
sed '/if build in ("before", "after"):/,+1d' "$here/../2027-01-01-helper-resume/permutations.py" |
    python3 -B - "$work"
python3 -B "$here/variants.py" "$work"
bash "$here/calls.sh" "$work" "$out"
rm -r -- "$work/before/target" "$work/latest/target"
bash "$here/run.sh" "$work" "$out" "$2" "$3" "$stage"
python3 -B "$here/../2027-01-01-helper-resume/pairs.py" "$out" > "$out/pairs.tsv"
