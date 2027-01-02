# The before worker has already run --check for allocation counts and Callgrind.
count_release "$variant"
cmp "$P/before.check" "$P/$variant.check"
python3 -B "$P/alloc/count.py" "$P" >"$out/alloc.csv"
source "$E/reports.sh" >"$out/reports.txt"
instructions "$variant"
python3 -B "$E/instructions.py" "$P" "$variant" >"$out/instructions.csv"
for side in before "$variant"; do
    callgrind_annotate --inclusive=no --auto=no --threshold=100 --show-percs=no \
        "$P/$side.cg" >"$P/$side.self"
done
python3 -B "$V/scopes.py" "$P" "$variant" >"$out/self.csv"
