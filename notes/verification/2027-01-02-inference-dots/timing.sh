# Same 20 groups as the upper-bound comparison. Alternate within groups.
sed -e 's/"before", "seed", "equal"/"before", "forward"/' \
    -e '/^assert len(inputs) == 20/a inputs.update(stationarity=8, regression=8, pcatools=8, fit=12)' \
    -e 's/chunks = min(n, 8)/chunks = n if i < 5 else min(n, 8)/' \
    -e '/assert n % chunks == 0/a\            assert chunks % 2 == 0' \
    -e 's/%6/%len(orders)/g' "$U/time.py" >"$P/time.py"
sed 's/"before", "seed", "equal"/"before", "forward"/' "$U/summary.py" >"$P/time-summary.py"
