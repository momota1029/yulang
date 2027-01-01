#!/usr/bin/env bash
# Run from the checkout containing this record on x86-64 Linux, using a fresh directory.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
unset YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
place=$here/../2027-01-01-vm-placement
mkdir "$1"
out=$(realpath "$1")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
a=$2
b=$3
mode=${4:-final}
base=35b1a6fb4020a9a49f3ceb44789fc4eb0608f464
join=e9b221cbfed711cfb3465b154b988a9de1c3e581
bash "$place/prepare.sh" "$d"
python3 -B "$here/special.py" "$d"
if [[ $mode == inputs ]]; then
    mv "$d/inputs" "$d/special" "$out"
    exit 0
fi
mkdir "$d/base" "$d/join" "$out/trace"
git archive "$base" | tar xf - -C "$d/base"
git archive "$join" | tar xf - -C "$d/join"
if [[ $mode == split || $mode == step ]]; then
    mkdir "$d/$mode"
    git archive "$base" | tar xf - -C "$d/$mode"
    patch -p0 -d "$d/$mode" <"$here/$mode/experiment.patch"
fi
build() {
    local r=$d/$1 source=$2 features=$3
    export CARGO_TARGET_DIR=$r/target
    (cd "$source" && cargo build --locked --release -j6 -p yu-core --features "$features" --lib --bin yuami)
    cp "$r/target/release/yuami" "$r/yuami"
    bash "$place/link.sh" "$r" base both
}
if [[ $mode == step ]]; then
    for v in latest normal stepjit stepplain; do
        mkdir -p "$d/$v"
        features=syntax,pdf
        if [[ $v == latest || $v == stepjit ]]; then features+=,jit; fi
        src=$d/join
        if [[ $v == step* ]]; then src=$d/step; fi
        build "$v" "$src" "$features"
    done
    bash "$here/step.sh" "$d" "$out" "$b"
    exit 0
fi
[[ $mode == final || $mode == split ]]
for v in before after latest normal; do
    src=$d/base
    features=syntax,pdf
    extra=()
    if [[ $v == latest || $v == normal ]]; then
        src=$d/join
        if [[ $mode == split ]]; then
            src=$d/split
            extra=(publish recognize select_widths raise write_output format_value widen_value general_binary make_closure send_to)
        fi
    fi
    if [[ $v == before || $v == latest ]]; then features+=,jit; fi
    build "$v" "$src" "$features"
    bash "$here/order.sh" "$d" "$v" "$src"
    bash "$here/trace.sh" "$d/$v" "$a" "${extra[@]}" >"$out/trace/$v.tsv"
done
python3 -B "$here/size.py" "$d" >"$out/sizes.tsv"
python3 -B "$here/check.py" "$d" >"$out/check.tsv"
if [[ $mode == split ]]; then
    bash "$place/pair.sh" "$d" "$out/timing/jit-base-$a" "$a" before/base latest/base first cold main paths warm daily
    bash "$place/pair.sh" "$d" "$out/timing/plain-base-$a" "$a" after/base normal/base first cold main paths warm daily
else
    # Only the diagnostic CLI uses the instrumented source.
    mkdir "$d/probe-src"
    git archive "$base" | tar xf - -C "$d/probe-src"
    python3 -B "$here/count.py" "$d/probe-src"
    export CARGO_TARGET_DIR=$d/diagnostic
    (cd "$d/probe-src" && cargo build --locked -j4 -p yu-core --features syntax,pdf,jit --bin yuami)
    cp "$d/diagnostic/debug/yuami" "$d/probe"
    python3 -B "$here/profile.py" "$d" >"$out/counts.tsv"
    python3 -B "$here/profile.py" "$d" special >"$out/special.tsv"
    bash "$here/compare.sh" "$d" "$out/timing" "$a" "$b"
    bash "$here/launch.sh" "$d" "$out/timing" "$b"
    mkdir "$out/order-only"
    bash "$here/order-only.sh" "$d" "$out/order-only" "$a" "$b"
    python3 -B "$here/placement.py" "$d" >"$out/placement.tsv"
    for v in after normal; do
        bash "$place/footprint.sh" "$d" "$v" ordered "$a" >"$out/trace/cli-$v.tsv"
    done
    bash "$here/recheck.sh" "$d" "$out/recheck" "$a" full base
    bash "$here/recheck.sh" "$d" "$out/recheck" "$b" base full
    bash "$here/recheck.sh" "$d" "$out/quiet" "$b" base full
    bash "$here/recheck.sh" "$d" "$out/quiet" "$a" full base
    bash "$here/checked.sh" "$d" after "$d/base"
    bash "$here/checked.sh" "$d" normal "$d/join"
    bash "$here/checked-cli.sh" "$d" "$out/checked" "$a" "$b"
fi
python3 -B "$here/results.py" "$out" >"$out/results.tsv"
python3 -B "$here/paired.py" "$out" >"$out/paired.tsv"
