#!/usr/bin/env bash
# Use a new directory. Rebuild the reference and all variants in sequence.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
mkdir "$1"
df -h "$1"
out=$(realpath "$1")
cpu=$2
other=$3
here=$(realpath "$(dirname "$0")")
grow=$here/../2027-01-01-portable-loop
notes=$here/..
orig=$notes/2026-12-31-first-vm
dispatch=$notes/2026-12-31-portable-dispatch
ordered=$notes/2026-12-31-ordered-stores
hand=$notes/2026-12-31-loop-handoff
first=$notes/2026-12-31-first-traversal
link=$notes/2026-12-29-word-counts/link.sh
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$d/control" "$d/plain"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$notes/2026-12-31-loop-memory/cases.py" prepare "$d"
python3 -B "$ordered/cases_multi.py" prepare "$d"
python3 -B "$notes/2026-12-31-short-entry/reentry.py" prepare "$d/reentry"
python3 -B "$dispatch/paths.py" prepare "$d/paths"
bash "$dispatch/layout.sh" "$d"
python3 -B "$orig/ranges.py" prepare "$d"
ln -s "$d/ranges" "$d/plain/ranges"
python3 -B "$grow/streams.py" prepare "$d"
ln -s "$d/streams" "$d/plain/streams"
python3 -B "$here/repeated.py" prepare "$d"
python3 -B "$here/sizes.py" prepare "$d"
python3 -B "$here/edges.py" "$d/edges"
if [[ ${4:-all} == inputs ]]; then
    cp -R "$d"/{cases,control,ranges,repeated,sizes,edges} "$out"
    cp -R "$d/paths/cases" "$out/paths"
    exit 0
fi
base=896d4d335e017c329819fc1d0911dfdd1d0ed494
initial=299d7ea93cc84bbac1e3bbadc5582765d31d2db5
fixed=794b2b29e08615dff170c732a2330d95267904cb
stride=e962770e35c185ee30fd7251b7b17bf48a32d320
final=d46f7801e48a7aa89641406ec50dd3501e3da62c
mkdir "$d/src" "$out"/{layout,requests}
git archive "$base" | tar xf - -C "$d/src"
sed 's/for _ in 0\.\.16 {/for _ in 0..111 {/' "$hand/steps.rs" >"$d/after.rs"
for variant in base initial fixed stride final; do
    v=jit
    case $variant in
        base) v=base ;;
        initial) git diff --binary "$initial^" "$initial" -- crates | git -C "$d/src" apply ;;
        fixed) git diff --binary "$initial" "$fixed" -- crates | git -C "$d/src" apply ;;
        stride) git diff --binary "$fixed" "$stride" -- crates | git -C "$d/src" apply ;;
        final) git diff --binary "$stride" "$final" -- crates | git -C "$d/src" apply ;;
    esac
    for mode in jit plain; do
        root=$d
        features=syntax,pdf,jit
        if [[ $mode == plain ]]; then root=$d/plain; features=syntax,pdf; fi
        export CARGO_TARGET_DIR=$root/target
        bin=$CARGO_TARGET_DIR/release
        (
            cd "$d/src"
            if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core; fi
            cargo build --release --locked -p yu-core -j5 --features "$features" --lib
        ) >"$out/$mode-$variant.log" 2>&1
        if [[ $variant == fixed ]]; then mv "$root/run-jit" "$root/run-initial"; fi
        bash "$first/cold-link.sh" "$bin" "$root/run-cold-$v"
        bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$root/run-$v"
        bash "$link" "$d/after.rs" "$bin" "$root/after-$v"
        "$root/after-$v" "$d/paths/cases/"*.yu >"$out/$mode-$variant.tsv"
        cmp "$dispatch/after-jit.tsv" "$out/$mode-$variant.tsv"
    done
    bash "$here/requests.sh" "$d" "$v" "$out/requests"
    detail=
    if [[ $variant == base || $variant == final ]]; then detail=$out/requests/memset-$variant.tsv; fi
    bash "$here/columns.sh" "$d" "$d/run-cold-$v" "$cpu" "$detail" >"$out/requests/columns-$variant.tsv"
    "$d/alloc-$v" "$d/sizes/"*.yu >"$out/requests/sizes-$variant.tsv"
    "$d/alloc-$v" "$d/edges/"*.yu >"$out/requests/edges-$variant.tsv"
    if [[ $v == base ]]; then
        bash "$orig/trace.sh" "$d" "$cpu" "$v" >"$out/layout/base.tsv"
        bash "$here/layout.sh" "$d" "$out/layout" "$cpu" "$other"
    else
        for suite in paths cases ranges repeated; do
            mv "$out/requests/$suite-$v.tsv" "$out/requests/$suite-$variant.tsv"
        done
        mkdir "$out/$variant"
        bash "$orig/trace.sh" "$d" "$cpu" "$v" >"$out/$variant/trace.tsv"
        bash "$here/suites.sh" "$d" "$out/$variant" "$cpu" "$other"
    fi
    python3 -B "$here/tls.py" "$d/trace-$v" >"$out/requests/tls-$variant.tsv"
    if [[ $variant == fixed || $variant == stride || $variant == final ]]; then
        dir=$out
        if [[ $variant != final ]]; then dir=$out/$variant; fi
        mkdir "$dir/side" "$dir/regroup"
        bash "$here/side.sh" "$d" "$dir/side" "$other"
        bash "$here/regroup.sh" "$d" "$dir/regroup" "$d/trace-jit" "$cpu" "$other"
        if [[ $variant != final ]]; then
            mv "$d/regroup" "$d/regroup-$variant"
            mv "$d/side" "$d/side-$variant"
            mv "$d/plain/side" "$d/plain/side-$variant"
        fi
    fi
done
python3 -B "$here/results.py" "$out" >"$out/results.tsv"
