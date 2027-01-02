# Sample the optimized library without adding scopes inside the solver.
source "$N/2027-01-01-inference-cold/paths.sh"
mkdir -p "$P/sample"
cp "$O/sample.rs" "$P/sample/probe.rs"
sed 's/"-O", Path/"-O", "-Cforce-frame-pointers=yes", "-Cdebuginfo=line-tables-only", Path/' \
    "$P/bench/compare.py" >"$P/sample/link.py"
python3 -B "$P/sample/link.py" --link "$P/build/release" "$P/bench/stack"
time timeout 240 taskset -c "${CPU:-10}" "$P/bench/stack" "${files[@]}" >"$P/stack.bin" 2>"$P/stack.base"
python3 -B "$O/stacks.py" "$P" stack
python3 -B "$O/fold.py" "$P" >"$P/calls.folded"
python3 -B "$O/chart.py" "$P/calls.folded" >"$P/profile.svg"
