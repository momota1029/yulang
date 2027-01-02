instructions() {
    time timeout 195 taskset -c "${CPU:-10}" valgrind --tool=callgrind --compress-strings=no \
        --callgrind-out-file="$P/$1.cg" "$P/bench/$1" --check >"$P/$1.cg-check" 2>"$P/$1.cg-log"
    cmp "$P/$1.check" "$P/$1.cg-check"
    callgrind_annotate --inclusive=yes --auto=no --threshold=100 --show-percs=no "$P/$1.cg" >"$P/$1.ir"
}
