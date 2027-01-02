if [[ ! -d "$P/diffs" ]]; then
    python3 -B "$M/differential.py" "$P/diffs"
    python3 -B "$M/frontiers.py" "$P/fronts"
fi
B=$N/2027-01-02-inference-cooccurrence
L=$N/2027-01-02-inference-local
F=$N/2027-01-02-inference-fields
for side in before "$variant"; do
    if [[ $side == before && -f $P/before.reports ]]; then continue; fi
    timeout 175 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
        "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
        "$L"/cases/*.yu "$F"/cases/*.yu "$F/equality.yu" >"$P/$side.reports"
done
cmp "$P/before.reports" "$P/$variant.reports"
python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/$variant.reports"
