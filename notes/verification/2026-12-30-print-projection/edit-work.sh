set -euo pipefail
ulimit -s 65536
d=$1
cli=$2
tag=$3
fixture=$4
unset YUAMI_CACHE YULANG_CACHE
export SOURCE_DATE_EPOCH=1800000000
mkdir -p "$d"
for k in paper long short math; do
    name=$tag-$k
    path=$d/$name
    mkdir "$path"
    cd "$path"
    export XDG_CACHE_HOME=$path/cache
    mkdir -m700 "$XDG_CACHE_HOME"
    sed 's/Notes on intervals/Proof of intervals/' "$fixture/$k/article.yu" > article.yu
    touch -d @1800000000 article.yu
    "$cli" article.yu -o old.pdf
    file=$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)
    touch -d @1800000000 "$file"
    cp "$fixture/$k/article.yu" article.yu
    touch -d @1800000000 article.yu
    valgrind --tool=callgrind --callgrind-out-file="$d/$name.cg" \
        "$cli" article.yu -o new.pdf >output 2>work.log
    test "$(stat -c %Y "$file")" = 1800000000
    ! cmp -s old.pdf new.pdf
    cmp "$fixture/$k/Main-default.pdf" new.pdf
    awk -v tag="$name" '/^summary:/ {printf "%s\t%s\n", tag,$2}' "$d/$name.cg" | tee -a "$d/ir.tsv"
    for incl in yes no; do
        callgrind_annotate --auto=no --inclusive=$incl --threshold=99 "$d/$name.cg" >"$d/$name-$incl.txt"
    done
done
