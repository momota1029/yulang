python3 -B "$M/differential.py" "$P/diffs"
python3 -B "$M/frontiers.py" "$P/fronts"
B=$N/2027-01-02-inference-cooccurrence
L=$N/2027-01-02-inference-local
F=$N/2027-01-02-inference-fields
for side in before forward; do
    timeout 175 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
        "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
        "$L"/cases/*.yu "$F"/cases/*.yu "$F/equality.yu" >"$P/$side.reports"
done
cmp "$P/before.reports" "$P/forward.reports"
python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/forward.reports"
