set -eu -o pipefail
ulimit -s 65536
w=$1
version=$2
exe="$w/target-$version/release/examples/math_pdf"
for task in paths graphics; do
    src=examples/yumark_$task/main.yu
    dest="$w/$task-$version"
    "$exe" --flow "$src" "$dest.pdf"
    "$exe" --html "$src" "$dest.html"
    for ext in pdf html; do cmp "$w/$task-before.$ext" "$dest.$ext"; done
    /usr/bin/time -o "$dest.time" -f '%e' timeout 90 taskset -c 12 valgrind --tool=callgrind \
        --callgrind-out-file="$dest.cg" "$exe" --timings --flow "$src" "$dest.cg.pdf" 2> "$dest.log"
    cmp "$w/$task-before.pdf" "$dest.cg.pdf"
    callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$dest.cg" > "$dest.cg-text"
done
