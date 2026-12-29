# Profile a process without reuse and a second one with a checked program.
set -euo pipefail
d=$1
cli=$2
tag=$3
examples=$4
mkdir -p "$d"
export SOURCE_DATE_EPOCH=1800000000
ulimit -s 65536
for case in paper long; do
    cd "$examples/$case"
    reference=Main-default.pdf
    [[ -f $reference ]] || reference=Yuami-default.pdf
    for mode in off same; do
        name=$tag-$case-$mode
        export XDG_CACHE_HOME=$d/$name-private
        mkdir -m700 "$XDG_CACHE_HOME"
        if [[ $mode == same ]]; then
            [[ $tag == main2 ]] && continue
            unset YUAMI_CACHE YULANG_CACHE
            "$cli" article.yu -o "$d/$name-prepare.pdf" >"$d/$name-prepare.out" 2>"$d/$name-prepare.log"
            cmp "$d/$name-prepare.pdf" "$reference"
            file=$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)
            before=$(stat -c %y "$file")
        else
            export YUAMI_CACHE=off YULANG_CACHE=off
        fi
        valgrind --tool=callgrind --callgrind-out-file="$d/$name.cg" \
            "$cli" article.yu -o "$d/$name.pdf" >"$d/$name.out" 2>"$d/$name.log"
        if [[ $mode == same ]]; then test "$before" = "$(stat -c %y "$file")"; fi
        cmp "$d/$name.pdf" "$reference"
        awk -v tag="$name" '/^summary:/ {printf "%s\t%s\n", tag,$2}' "$d/$name.cg" | tee -a "$d/ir.tsv"
        for incl in yes no; do
            callgrind_annotate --auto=no --inclusive=$incl --threshold=99 "$d/$name.cg" >"$d/$name-$incl.txt"
        done
    done
done
